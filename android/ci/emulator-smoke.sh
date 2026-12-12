#!/usr/bin/env bash
# Run only against our disposable local API 33 emulator. Never select a device by default.
set -euo pipefail
umask 077
if [[ $# != 2 ]]; then
    echo "Usage: $0 ADMIN_DEBUG_APK TESTNET_DEBUG_APK" >&2
    exit 2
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
device() { timeout 30 "$adb" -P "$server" -s "emulator-$port" "$@"; }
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
device shell wm dismiss-keyguard
smoke() {
    local apk=$1 pkg=$2 title=$3 run attempt
    "$aapt" dump badging "$apk" >"$work/badging"
    grep -Fq "package: name='$pkg' " "$work/badging"
    grep -Fxq 'application-debuggable' "$work/badging"
    device install -g "$apk"
    for run in 1 2; do
        device shell am force-stop "$pkg"
        device shell am start -W -n "$pkg/eth.winterlock.admin.MainActivity" >"$work/start"
        grep -Fq 'Status: ok' "$work/start"
        for attempt in {1..10}; do
            if device exec-out uiautomator dump /dev/tty >"$work/ui" &&
               grep -Fq "package=\"$pkg\"" "$work/ui" &&
               grep -Fq "text=\"$title\"" "$work/ui" &&
               grep -Fq 'text="Make new words"' "$work/ui"; then
                echo "$title home screen verified on cold start $run"
                break
            fi
            if (( attempt == 10 )); then echo "$title home screen unavailable" >&2; exit 1; fi
            sleep 1
        done
    done
}
smoke "$1" eth.winterlock.admin 'Winterlock Signer'
smoke "$2" eth.winterlock.admin.testnet 'Winterlock Signer (Testnet)'
