#!/bin/sh
# Extract Ubuntu packages locally without modifying the system installation.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .lake/assimp
cd .lake/assimp
apt-get download assimp-utils libassimp6 libdraco9 libminizip1t64 libpugixml1v5
for file in ./*.deb; do dpkg-deb -x "$file" .; done
LD_LIBRARY_PATH="$PWD/usr/lib/$(dpkg-architecture -qDEB_HOST_MULTIARCH)" usr/bin/assimp version
