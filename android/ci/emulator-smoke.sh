#!/usr/bin/env bash
# Run only against our disposable local API 33 emulator. Never select a device by default.
set -euo pipefail
umask 077
if [[ $# != 2 && $# != 3 ]]; then
    echo "Usage: $0 ADMIN_DEBUG_APK TESTNET_DEBUG_APK [UPGRADE_FIXTURE_DIR]" >&2
    exit 2
fi
fixtures=${3:-}
if [[ $# == 3 ]]; then
    for fixture in "$fixtures"/{admin,testnet}-{before,after,test}.apk "$fixtures/preview.apk"; do
        [[ -n $fixtures && -s $fixture ]] || { echo "Missing fixture: $fixture" >&2; exit 2; }
    done
fi
sdk=${ANDROID_HOME:?Set ANDROID_HOME to the Android SDK}
adb=$sdk/platform-tools/adb
aapt=$sdk/build-tools/35.0.0/aapt
emu_sdk=${EMULATOR_SDK_ROOT:-$sdk}
image=system-images/android-33/default/x86_64
[[ -x $adb && -x $aapt && -x $emu_sdk/emulator/emulator && -f $emu_sdk/$image/system.img ]] || {
    echo "Install the emulator, $image, platform-tools and build-tools 35.0.0." >&2
    exit 1
}
work=$(mktemp -d "${TMPDIR:-/tmp}/winterlock-smoke.XXXXXXXX")
export HOME=$work ANDROID_USER_HOME=$work/.android ANDROID_AVD_HOME=$work/avd
export ANDROID_EMULATOR_HOME=$ANDROID_USER_HOME ANDROID_HOME=$emu_sdk ANDROID_SDK_ROOT=$emu_sdk
unset ANDROID_SERIAL ADB_SERVER_SOCKET ADB_VENDOR_KEYS
export ADB_MDNS_AUTO_CONNECT=0 ADB_LOCAL_TRANSPORT_MAX_PORT=5553
name="signer-$$"
avd=$ANDROID_AVD_HOME/$name.avd
mkdir -p "$avd" "$ANDROID_USER_HOME"
cleanup() {
    local status=$?
    if (( status != 0 )); then echo "Emulator smoke test failed" >&2; fi
    for pid in "${emulator_pid:-}" "${server_pid:-}"; do
        if [[ -n $pid ]]; then
            kill "$pid" 2>/dev/null || true
            wait "$pid" 2>/dev/null || true
        fi
    done
    rm -rf -- "$work"
}
trap cleanup EXIT
trap 'exit 1' INT TERM
cat > "$ANDROID_AVD_HOME/$name.ini" <<EOF
avd.ini.encoding=UTF-8
path=$avd
target=android-33
EOF
cat > "$avd/config.ini" <<EOF
AvdId=$name
abi.type=x86_64
hw.cpu.arch=x86_64
hw.cpu.ncore=4
hw.ramSize=2560
hw.gpu.enabled=yes
hw.gpu.mode=swiftshader
hw.lcd.height=1600
hw.lcd.width=800
hw.lcd.density=320
hw.camera.back=emulated
hw.camera.front=none
hw.keyboard=yes
disk.dataPartition.size=4294967296
skin.dynamic=yes
skin.name=800x1600
skin.path=800x1600
image.sysdir.1=$image/
tag.id=default
tag.display=Default
EOF
# Choose a free console/transport pair and an independent adb server port.
read -r port server < <(python3 - <<'PY'
import socket
with socket.socket() as server:
    server.bind(('127.0.0.1', 0))
    for port in range(5584, 5553, -2):
        with socket.socket() as console, socket.socket() as transport:
            try:
                console.bind(('127.0.0.1', port))
                transport.bind(('127.0.0.1', port + 1))
            except OSError:
                continue
            print(port, server.getsockname()[1])
            break
PY
)
export ANDROID_ADB_SERVER_PORT=$server
"$adb" -P "$server" --one-device "$name" server nodaemon >"$work/adb.log" 2>&1 &
server_pid=$!
"$emu_sdk/emulator/emulator" -avd "$name" -port "$port" -accel on -gpu swiftshader \
    -no-window -no-boot-anim -no-audio -no-snapshot -no-metrics >"$work/emulator.log" 2>&1 &
emulator_pid=$!
device() { timeout "${adb_timeout:-30}" "$adb" -P "$server" -s "emulator-$port" "$@"; }
echo "Booting fresh Android 13 AVD $name"
deadline=$((SECONDS + 360))
while true; do
    sleep 2
    kill -0 "$emulator_pid" "$server_pid"
    if (( SECONDS > deadline )); then echo 'Emulator boot timed out' >&2; exit 1; fi
    if [[ $(device get-state 2>/dev/null || true) == device ]] &&
       [[ $(device shell getprop sys.boot_completed) == 1 ]]; then break; fi
done
# Verify ownership before installing anything, including after a potential port race.
device emu avd name | tr -d '\r' | grep -Fx "$name" >/dev/null
# Keep the disposable display awake during slow installs and Keystore checks.
# Once the PIN is set, a screen timeout would lock the test activity behind it.
device shell settings put system screen_off_timeout 1800000
device shell input keyevent KEYCODE_WAKEUP
device shell wm dismiss-keyguard
if [[ -n $fixtures ]]; then
    # A disposable lock screen enables Android Keystore's authentication window.
    # Send the generated PIN to the guest on stdin and suppress Android's echo.
    # shellcheck disable=SC2016  # $pin is read and expanded by the guest shell.
    python3 -c 'import secrets; print(10000000 + secrets.randbelow(90000000))' |
        device shell -T 'read -r pin && locksettings set-pin "$pin" && locksettings verify --old "$pin"' \
            >/dev/null 2>&1 || { echo 'Failed to prepare AVD lock screen' >&2; exit 1; }
fi

check_debug() {
    "$aapt" dump badging "$1" >"$work/badging"
    grep -Fq "package: name='$2' " "$work/badging"
    grep -Fxq 'application-debuggable' "$work/badging"
}

check_code() {
    device shell dumpsys package "$1" >"$work/package"
    grep -Eq "^[[:space:]]*versionCode=$2[[:space:]]" "$work/package" ||
        { echo "$1 expected installed code $2" >&2; exit 1; }
}

instrument() {
    local pkg=$1 phase=$2
    adb_timeout=150 device shell am instrument -w -e phase "$phase" \
        "$pkg.test/eth.winterlock.admin.UpgradeCheck" >"$work/instrument" 2>&1
    grep -Fq "UPGRADE_${phase^^}_OK" "$work/instrument" ||
        {
            echo "$pkg upgrade phase $phase failed" >&2
            grep -E '^INSTRUMENTATION_RESULT: failed=' "$work/instrument" >&2 || true
            exit 1
        }
}

abandon() {
    # Stage the actual replacement APK, then interrupt the update before commit.
    local size reply session
    size=$(stat -c %s "$1")
    reply=$(device shell pm install-create -r -t -g -S "$size")
    session=$(sed -n 's/^Success: created install session \[\([0-9]*\)\].*/\1/p' <<<"$reply")
    [[ $session =~ ^[0-9]+$ ]]
    device shell -T pm install-write -S "$size" "$session" base.apk - <"$1" | grep '^Success' >/dev/null
    device shell pm install-abandon "$session" | grep '^Success' >/dev/null
}

upgrade() {
    local pkg=$1 variant=$2 old=$3 new=$4
    local before="$fixtures/$variant-before.apk" after="$fixtures/$variant-after.apk"
    check_debug "$before" "$pkg"
    check_debug "$after" "$pkg"
    device install -t -g "$before"
    device install -t "$fixtures/$variant-test.apk"
    check_code "$pkg" "$old"
    instrument "$pkg" seed
    device shell am force-stop "$pkg"
    abandon "$after"
    check_code "$pkg" "$old"
    instrument "$pkg" interrupted
    device install -r -t -g "$after"
    check_code "$pkg" "$new"
    if device install -r -t -g "$before" >"$work/downgrade" 2>&1; then
        echo "$pkg accepted a downgrade" >&2
        exit 1
    fi
    grep -Fq 'INSTALL_FAILED_VERSION_DOWNGRADE' "$work/downgrade"
    check_code "$pkg" "$new"
    instrument "$pkg" verify
    echo "$pkg verified state across abandoned install, upgrade $old to $new and rejected downgrade"
}

smoke() {
    local apk=$1 pkg=$2 title=$3 activity=$4 shown=$5 run attempt
    check_debug "$apk" "$pkg"
    if [[ -n $fixtures && $# -gt 5 ]]; then
        upgrade "$pkg" "${@:6}"
    else
        device install -g "$apk"
    fi
    for run in 1 2; do
        device shell am force-stop "$pkg"
        device shell am start -W -n "$pkg/eth.winterlock.admin.$activity" >"$work/start"
        grep -Fq 'Status: ok' "$work/start"
        for attempt in {1..10}; do
            if device exec-out uiautomator dump /dev/tty >"$work/ui" &&
               grep -Fq "package=\"$pkg\"" "$work/ui" &&
               grep -Fq "text=\"$title\"" "$work/ui" &&
               grep -Fq "text=\"$shown\"" "$work/ui"; then
                echo "$title home screen verified on cold start $run"
                break
            fi
            if (( attempt == 10 )); then
                echo "$title home screen unavailable" >&2
                # Include only the foreground package name.
                grep -Eo 'package="[A-Za-z0-9._]+"' "$work/ui" | sort -u >&2 || true
                exit 1
            fi
            sleep 1
        done
    done
}
smoke "$1" eth.winterlock.admin 'Winterlock Signer' MainActivity 'Signing disabled' admin 3 4
smoke "$2" eth.winterlock.admin.testnet 'Winterlock Signer (Testnet)' SignerActivity 'Make new words' testnet 5 6
if [[ -n $fixtures ]]; then
    smoke "$fixtures/preview.apk" eth.winterlock.admin.testnet.preview 'Winterlock Signer (Preview)' SignerActivity 'Make new words'
    check_code eth.winterlock.admin 4
    check_code eth.winterlock.admin.testnet 6
fi
