//! The tool on a terminal: how it reads the words there and asks before it signs. A test in the
//! program itself has no terminal, so `check/terminal.py` runs the built tool on terminals of its
//! own and looks at what they showed. Needs python3, bash and stty.

use std::process::Command;

#[test]
fn the_tool_on_a_terminal() {
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/check/terminal.py");
    let run = Command::new("python3").arg(script).arg(env!("CARGO_BIN_EXE_winterlock-exit")).output().expect("python3 runs the terminal cases");
    assert!(run.status.success(), "{}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
}
