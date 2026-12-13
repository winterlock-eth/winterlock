#!/usr/bin/env python3
"""Assemble the public Signer page from approved release pins and verified files."""
import argparse
from html import escape
import json
from pathlib import Path
import re
import shutil
import tempfile

from build import HERE, PACKAGES, require
from verify import member, unique_object, verify_bundle

SITE = HERE.parent / "site"
REPO = "https://github.com/winterlock-eth/winterlock"
LEGACY_TAG = "android-v0.3.0"
LEGACY_DIGEST = "12e9f71a62a961bbea7729805513d2e39958b1e4bb98289126505d89a36057ca"


def link(url, label, style=""):
    return f'<a class="{style}" href="{escape(url, quote=True)}">{escape(label)}</a>'


def article(m, legacy=False):
    admin = m["variant"] == "admin"
    kind = "Admin approvals only" if admin else "Admin approvals and payments"
    label = "Winterlock admin" if legacy else ("Winterlock Signer" if admin else "Winterlock Signer (Testnet)")
    tag = m["tag"]
    base = f"{REPO}/releases/download/{tag}/" if legacy else f"downloads/{tag}/"
    notes = f"{REPO}/releases/tag/{tag}"
    description = ("The phone approves key changes. The extension signs transfers." if admin else
                   "The phone also signs transfers. Use the matching companion extension.")
    if legacy:
        description += " This earlier release predates signed manifests. Verify the APK certificate and checksum."
    sources = [link(notes, "Release notes"), link(f'{REPO}/tree/{m["commit"]}', "Source"),
               link(base + "SHA256SUMS", "Checksums")]
    if not legacy:
        sources.extend([link(base + "release.json", "Manifest"), link(base + "release.json.sig", "Signature"),
                        link("manifest-key.pem", "Verification key"),
                        link(f'{REPO}/releases/download/{tag}/{m["file"]}', "GitHub mirror")])
    file = m["file"]
    return f"""<article class="release">
      <p class="eyebrow">{kind} · Testnet only</p>
      <h3>{label} {escape(m['version'])}</h3>
      <p>{description}</p>
      <p>Android 6 or later · Extension {escape(', '.join(m['compatibleExtensions']))}</p>
      {link(base + file, ('Download legacy APK from GitHub' if legacy else 'Download APK') + f" · {m['size']/1000000:.1f} MB", 'download')}
      <p class="links">{' · '.join(sources)}</p>
      <dl><dt>Android package</dt><dd><code>{PACKAGES[m["variant"]]}</code></dd>
        <dt>File</dt><dd><code>{escape(file)}</code></dd>
        <dt>SHA-256 of APK</dt><dd><code>{m['sha256']}</code></dd>
        <dt>SHA-256 of signing certificate</dt><dd><code>{m['certificateSha256']}</code></dd></dl>
      </article>"""


def stage(pin, bundles, dest, policy, key):
    tag, variant = pin["tag"], pin["variant"]
    require(variant in PACKAGES and re.fullmatch(r"android-v\d+\.\d+\.\d+(?:-testnet\.\d+)?", tag),
            "Invalid release selection")
    require(bundles is not None, "Set SIGNER_BUNDLES to the approved download directory")
    folder = dest / "downloads" / tag
    folder.mkdir(parents=True)
    # Copy only the expected files. Verify the exact bytes that will be served.
    for name in ("release.json", "release.json.sig", "SHA256SUMS",
                 f'winterlock-signer-{variant}-{tag.removeprefix("android-v")}.apk'):
        shutil.copyfile(member(bundles / tag, name), folder / name)
    manifest = verify_bundle(folder, policy, key, variant, tag)
    require(manifest["commit"] == pin["commit"] and manifest["sha256"] == pin["sha256"],
            "Release differs from the publication approval")
    return manifest


def render(output, bundles, *, preview=False):
    policy = json.loads((HERE / "policy.json").read_text(), object_pairs_hook=unique_object)
    require(policy["channel"] == "release", "Public pages require the release policy")
    pins = json.loads((SITE / "releases.json").read_text(), object_pairs_hook=unique_object)
    require(isinstance(pins, list), "Expected an approved release list")
    template = (SITE / "index.html").read_text()
    require(template.count("<!-- RELEASES -->") == 1, "Missing release slot")
    cards = []
    destination = output / "signer"
    require(not destination.exists(), f"Output exists: {destination}")
    with tempfile.TemporaryDirectory(dir=output) as temp:
        dest = Path(temp) / "signer"
        dest.mkdir()
        if preview:
            cards.append("<p>Downloads are disabled in this preview.</p>")
        else:
            if pins:
                key = dest / "manifest-key.pem"
                shutil.copyfile(member(SITE, key.name), key)
                for pin in pins:
                    cards.append(article(stage(pin, bundles, dest, policy, key)))
            # The signed APK and fingerprint were checked independently for this historical release.
            cards.append(article(dict(variant="admin", tag=LEGACY_TAG, version="0.3.0",
                commit="2fc5a95ef66889700c4da80dd000bf2c6e5a8200", compatibleExtensions=["0.3.0"],
                size=6299135, file="winterlock-admin-0.3.0.apk", sha256=LEGACY_DIGEST,
                certificateSha256=policy["variants"]["admin"]["certificateSha256"]), True))
            cards.append('<p class="links">' + link(f"{REPO}/releases/tag/android-v0.1.0", "Previous version 0.1.0") + "</p>")
        html = '<section class="releases" id="downloads"><h2>Downloads</h2>' + "\n".join(cards) + "</section>"
        (dest / "index.html").write_text(template.replace("<!-- RELEASES -->", html))
        dest.rename(destination)


def navigation(output):
    # The current extension page links directly to the old APK. The parallel launch
    # layout moves that link to the hardware page. Keep both generated layouts usable.
    old = f"{REPO}/releases/tag/{LEGACY_TAG}"
    for route in ("extension", "hardware-wallet"):
        page = output / route / "index.html"
        if not page.is_file():
            continue
        html = page.read_text()
        if 'href="../signer/"' in html:
            continue
        if f'href="{old}"' in html:
            html = html.replace(f'href="{old}"', 'href="../signer/"').replace(
                "Android admin app · Developer release", "Winterlock Signer for Android").replace(
                ">Android admin app</a>", ">Winterlock Signer for Android</a>")
        else:
            marker = "Compare offline signing options →</a>"
            require(route == "extension" and html.count(marker) == 1, f"Add a link to ../signer/ in {page}")
            html = html.replace(marker, marker + '\n        ' +
                                link("../signer/", "Winterlock Signer for Android →", "more-link"))
        page.write_text(html)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--bundles", type=Path)
    parser.add_argument("--preview", action="store_true")
    args = parser.parse_args()
    render(args.out, args.bundles, preview=args.preview)
    navigation(args.out)
