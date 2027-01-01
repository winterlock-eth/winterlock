#!/usr/bin/env python3
"""The exit tool on a terminal: the cases that need one, which a unit test can't have.

    python3 exit/check/terminal.py PATH-OF-THE-BUILT-TOOL

Each case runs the tool, or a shell that runs it, on a terminal of its own and looks at what that
terminal showed. The words are the public test words. `cargo test` runs this (tests/terminal.rs),
and so does check.sh with the released tool. Needs bash, sh and stty.
"""

import os
import pty
import select
import subprocess
import sys
import tempfile
import termios
import time

HERE = os.path.dirname(os.path.abspath(__file__))
# A state file for the 12 test words on Sepolia: their member as the only owner of its own Safe.
# No such wallet is on the network; the hashes that a contract would hold are made up.
STATE = os.path.join(HERE, "abandon-state.json")

WORDS = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about"
# 24 words whose first 12 are the phrase above: a first line that would pass alone.
WORDS_24 = WORDS + " abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon almost"
PROMPT = "they are not shown): "
QUESTION = "Sign this? Type yes and press Enter."
OWNER = "0x00000000000000000000000000000000000000f1"


class Failed(Exception):
    pass


def check(condition, what, shown=""):
    if not condition:
        raise Failed(f"{what}\n--- the terminal showed:\n{shown}")


class Terminal:
    """A program on a new terminal."""

    def __init__(self, argv, env=None):
        self.pid, self.fd = pty.fork()
        if self.pid == 0:
            try:
                os.execvpe(argv[0], argv, os.environ if env is None else env)
            finally:
                os._exit(127)
        self.raw = b""
        self.looked = 0
        self.open = True

    def shown(self):
        return self.raw.decode("utf8", "replace").replace("\r", "")

    def pump(self, seconds):
        """Takes what the terminal shows, for up to `seconds`. False once the terminal is closed."""
        if not self.open:
            return False
        ready, _, _ = select.select([self.fd], [], [], seconds)
        if ready:
            try:
                data = os.read(self.fd, 65536)
            except OSError:
                data = b""
            if not data:
                self.open = False
                return False
            self.raw += data
        return True

    def expect(self, text, seconds=180):
        """Waits until the terminal has shown `text` after what the last call waited for."""
        end = time.time() + seconds
        while True:
            at = self.shown().find(text, self.looked)
            if at >= 0:
                self.looked = at + len(text)
                return
            check(time.time() < end and self.pump(0.1), f"The terminal never showed: {text}", self.shown())

    def send(self, text):
        os.write(self.fd, text.encode())

    def echo(self):
        """Whether the terminal shows what is typed."""
        return bool(termios.tcgetattr(self.fd)[3] & termios.ECHO)

    def end(self, seconds=180):
        """Waits for the program to end. Its exit code."""
        end = time.time() + seconds
        while self.pump(0.1):
            check(time.time() < end, "The program did not end", self.shown())
        _, status = os.waitpid(self.pid, 0)
        return os.waitstatus_to_exitcode(status)


def field(text, name):
    for line in text.splitlines():
        if line.strip().startswith(name + ":"):
            return line.split(":", 1)[1].strip()
    raise Failed(f"No line {name}: in\n{text}")


def piped(tool, words, *args):
    """The tool without a terminal, with the words on standard input."""
    return subprocess.run([tool, *args], input=words.encode(), capture_output=True, start_new_session=True)


def shell(folder):
    """An interactive shell on a terminal, with a history file of its own."""
    env = dict(os.environ, PS1="ready> ", HISTFILE=os.path.join(folder, "history"), HOME=folder, TERM="dumb")
    env.pop("PROMPT_COMMAND", None)
    terminal = Terminal(["bash", "--norc", "--noprofile", "-i"], env)
    terminal.expect("ready> ")
    return terminal


def in_a_shell(tool, folder, typed):
    """Runs `addresses` in an interactive shell and gives `typed` at the prompt for the words.
    What the terminal showed, and the shell's history."""
    terminal = shell(folder)
    terminal.send(f"'{tool}' addresses\n")
    terminal.expect(PROMPT)
    terminal.send(typed)
    terminal.expect("ready> ")
    terminal.send("exit\n")
    terminal.end()
    history = os.path.join(folder, "history")
    return terminal.shown(), open(history).read() if os.path.exists(history) else ""


def nothing_leaked(shown, history):
    check("abandon" not in shown and "about" not in shown.replace("about to", ""), "The terminal showed a word", shown)
    check("abandon" not in history, "The shell's history holds a word", history)
    check("command not found" not in shown, "The shell ran what was typed for the tool", shown)


# --- the words ---


def typed_words_are_not_shown(tool, folder, member):
    # `stty -a` after the tool says how it left the terminal.
    terminal = Terminal(["sh", "-c", '"$0" addresses; echo "ended $?"; stty -a', tool])
    terminal.expect(PROMPT)
    check(not terminal.echo(), "The echo is on while the tool waits for the words", terminal.shown())
    terminal.send(WORDS + "\n")
    terminal.expect("ended 0")
    terminal.end()
    shown = terminal.shown()
    check("abandon" not in shown, "The terminal showed a word", shown)
    check(field(shown, "Member") == member[12], "Not the member of the 12 words", shown)
    settings = shown.split("ended 0")[1].replace(";", " ").split()
    check("echo" in settings and "-echo" not in settings and "icanon" in settings, "The terminal was not left as it was", shown)


def no_stty_no_words(tool, folder, member):
    # Without stty the echo can't be switched off: the tool must not read words there.
    terminal = Terminal([tool, "addresses"], dict(os.environ, PATH=os.path.join(folder, "empty")))
    code = terminal.end()
    shown = terminal.shown()
    check(code == 1, f"Exit code {code}", shown)
    check("echo could not be switched off" in shown and "No words were read." in shown and "< FILE" in shown, "No refusal that says how to go on", shown)
    check(PROMPT not in shown, "The tool asked for the words", shown)


def a_stty_that_leaves_the_echo_on(tool, folder, member):
    # A stty that reports success and changes nothing: the tool looks at the setting itself.
    fake = os.path.join(folder, "fake")
    os.mkdir(fake)
    with open(os.path.join(fake, "stty"), "w") as script:
        script.write('#!/bin/sh\ncase "$1" in\n  -g) echo 500:5:bf:8a3b ;;\n  -a) echo "speed 38400 baud; icanon echo echoe" ;;\nesac\nexit 0\n')
    os.chmod(os.path.join(fake, "stty"), 0o755)
    terminal = Terminal([tool, "addresses"], dict(os.environ, PATH=fake + os.pathsep + os.environ.get("PATH", "")))
    code = terminal.end()
    shown = terminal.shown()
    check(code == 1 and "echo could not be switched off" in shown and PROMPT not in shown, f"Exit code {code}, or no refusal", shown)


def words_on_two_lines(tool, folder, member):
    words = WORDS.split()
    shown, history = in_a_shell(tool, folder, " ".join(words[:6]) + "\n" + " ".join(words[6:]) + "\n")
    nothing_leaked(shown, history)
    check(field(shown, "Member") == member[12], "Not the member of the 12 words", shown)


def a_line_break_first(tool, folder, member):
    shown, history = in_a_shell(tool, folder, "\n" + WORDS + "\n")
    nothing_leaked(shown, history)
    check(field(shown, "Member") == member[12], "Not the member of the 12 words", shown)


def twelve_and_twelve_are_24(tool, folder, member):
    words = WORDS_24.split()
    shown, history = in_a_shell(tool, folder, " ".join(words[:12]) + "\n" + " ".join(words[12:]) + "\n")
    nothing_leaked(shown, history)
    check("almost" not in shown, "The terminal showed a word", shown)
    check(field(shown, "Member") == member[24], "Not the member of the 24 words", shown)


def typed_ahead_is_taken_and_refused(tool, folder, member):
    # A whole phrase, and a line after it that the shell would run.
    shown, history = in_a_shell(tool, folder, WORDS + "\necho it-went-to-the-shell\n")
    nothing_leaked(shown, history)
    check("it-went-to-the-shell" not in shown and "it-went-to-the-shell" not in history, "The shell got the line after the words", shown)
    check("Recovery words are 12 or 24 words. 14 came, on all lines together. None of them is used." in shown, "No refusal", shown)
    check("Member:" not in shown, "The first 12 words were used", shown)


def marks_of_a_paste_are_no_words(tool, folder, member):
    shown, history = in_a_shell(tool, folder, "\x1b[200~" + WORDS + "\x1b[201~\n")
    nothing_leaked(shown, history)
    check(field(shown, "Member") == member[12], "Not the member of the 12 words", shown)


# --- the question before signing ---


def add_owner(tool, folder, *more):
    return [tool, "add-owner", "--owner", OWNER, "--state", STATE, "--records", os.path.join(folder, "records"), *more]


def signed(folder):
    records = os.path.join(folder, "records")
    return os.path.isdir(records) and bool(os.listdir(records))


def yes_signs(tool, folder, member):
    terminal = Terminal(add_owner(tool, folder))
    terminal.expect(PROMPT)
    terminal.send(WORDS + "\n")
    terminal.expect(QUESTION)
    plan = terminal.shown()
    check("Nothing is signed yet." in plan and f"What it does: The Safe adds the owner {OWNER}." in plan, "No plan before the question", plan)
    check("After it:     1 of 2 owners must approve a transaction." in plan, "The plan does not say what the transaction sets", plan)
    check("data:" not in plan and not signed(folder), "Signed before the answer", plan)
    terminal.send("yes\n")
    code = terminal.end()
    shown = terminal.shown()
    check(code == 0 and signed(folder), f"Exit code {code}, or no record of a signature", shown)
    check("Signed. The transaction to send" in shown and '{"chainId": 11155111, "to": "0xADa50227E779AEf52e72C2ccb7e1849bd990E999", "value": "0", "data": "0x6a761202' in shown, "No transaction", shown)
    check("abandon" not in shown, "The terminal showed a word", shown)


def anything_else_signs_nothing(tool, folder, member):
    for answer in ["no\n", "\n", "y\n", "YES\n", "yes please\n", "\x04"]:
        terminal = Terminal(add_owner(tool, folder))
        terminal.expect(PROMPT)
        terminal.send(WORDS + "\n")
        terminal.expect(QUESTION)
        terminal.send(answer)
        code = terminal.end()
        shown = terminal.shown()
        check(code == 1 and not signed(folder), f"Exit code {code} after the answer {answer!r}, or a signature", shown)
        check("You did not answer yes. Nothing is signed." in shown and "The transaction to send" not in shown, f"No refusal after the answer {answer!r}", shown)
    # A yes that was typed before the question came is part of the text for the words.
    terminal = Terminal(add_owner(tool, folder))
    terminal.expect(PROMPT)
    terminal.send(WORDS + "\nyes\n")
    code = terminal.end()
    shown = terminal.shown()
    check(code == 1 and not signed(folder) and "13 came" in shown and QUESTION not in shown, f"Exit code {code}, or a yes from before the question counted", shown)


def words_from_a_file_and_the_question_on_the_terminal(tool, folder, member):
    words, errors = os.path.join(folder, "words"), os.path.join(folder, "errors")
    command = " ".join(f"'{part}'" for part in add_owner(tool, folder))
    terminal = Terminal(["sh", "-c", f"exec {command} < '{words}' 2> '{errors}'"])
    terminal.expect(QUESTION)
    # Standard error is a file here: the one who answers sees the plan on the terminal.
    check(f"What it does: The Safe adds the owner {OWNER}." in terminal.shown() and not signed(folder), "No plan on the terminal", terminal.shown())
    terminal.send("yes\n")
    code = terminal.end()
    check(code == 0 and signed(folder) and "abandon" not in terminal.shown(), f"Exit code {code}", terminal.shown())
    check("Nothing is signed yet." in open(errors).read(), "No plan on standard error", open(errors).read())


def no_terminal_needs_yes(tool, folder, member):
    run = piped(tool, WORDS, *add_owner(tool, folder)[1:])
    errors = run.stderr.decode()
    check(run.returncode == 1 and run.stdout == b"" and not signed(folder), f"Exit code {run.returncode}, or a signature", errors)
    check("Nothing is signed yet." in errors and "There is no terminal to ask on before signing." in errors and "--yes" in errors, "No refusal that says how to go on", errors)
    run = piped(tool, WORDS, *add_owner(tool, folder)[1:], "--yes")
    check(run.returncode == 0 and signed(folder) and b"Signed. The transaction to send" in run.stdout, f"Exit code {run.returncode}", run.stderr.decode())


CASES = [
    typed_words_are_not_shown,
    no_stty_no_words,
    a_stty_that_leaves_the_echo_on,
    words_on_two_lines,
    a_line_break_first,
    twelve_and_twelve_are_24,
    typed_ahead_is_taken_and_refused,
    marks_of_a_paste_are_no_words,
    yes_signs,
    anything_else_signs_nothing,
    words_from_a_file_and_the_question_on_the_terminal,
    no_terminal_needs_yes,
]


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    tool = os.path.abspath(sys.argv[1])
    wanted = sys.argv[2:]
    # What the words give, read without a terminal.
    member = {}
    for count, words in [(12, WORDS), (24, WORDS_24)]:
        run = piped(tool, words, "addresses")
        if run.returncode != 0:
            sys.exit(f"{tool} addresses failed: {run.stderr.decode()}")
        member[count] = field(run.stdout.decode(), "Member")
    if member[12] == member[24]:
        sys.exit("The 24 words give the member of their first 12.")
    failed = 0
    for case in CASES:
        if wanted and case.__name__ not in wanted:
            continue
        with tempfile.TemporaryDirectory() as folder:
            with open(os.open(os.path.join(folder, "words"), os.O_WRONLY | os.O_CREAT, 0o600), "w") as words:
                words.write(WORDS + "\n")
            try:
                case(tool, folder, member)
                print(f"ok      {case.__name__}")
            except Failed as why:
                failed += 1
                print(f"FAILED  {case.__name__}: {why}")
    if failed:
        sys.exit(f"{failed} of the terminal cases failed.")
    print("The terminal cases passed.")


if __name__ == "__main__":
    main()
