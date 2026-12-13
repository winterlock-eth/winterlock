#!/usr/bin/env bash
# GitHub-hosted Linux runner. Pin the exact Temurin archive including the interim patch.
set -euo pipefail
: "${RUNNER_TEMP:?}" "${GITHUB_ENV:?}" "${GITHUB_PATH:?}" "${ANDROID_HOME:?}"
jdk="$RUNNER_TEMP/signer-jdk"
mkdir -p "$jdk"
curl -fsSL --retry 3 'https://github.com/adoptium/temurin17-binaries/releases/download/jdk-17.0.21.1%2B2/OpenJDK17U-jdk_x64_linux_hotspot_17.0.21.1_2.tar.gz' -o "$jdk/archive.tar.gz"
echo "0b0ac5eab6db6abaec68c9913bcddb31321e5da411c45073d520d9c125e6f7b4  $jdk/archive.tar.gz" | sha256sum --check
tar -xzf "$jdk/archive.tar.gz" --strip-components=1 -C "$jdk"
echo "JAVA_HOME=$jdk" >> "$GITHUB_ENV"
echo "$jdk/bin" >> "$GITHUB_PATH"
export JAVA_HOME="$jdk"
export PATH="$jdk/bin:$PATH"
sdk="$ANDROID_HOME/cmdline-tools/latest/bin/sdkmanager"
"$sdk" --install 'platforms;android-35' 'build-tools;35.0.0' 'ndk;27.3.13750724' 'platform-tools'
rustup toolchain install 1.98.1 --profile minimal --target aarch64-linux-android,armv7-linux-androideabi,x86_64-linux-android
echo 'RUSTUP_TOOLCHAIN=1.98.1' >> "$GITHUB_ENV"
