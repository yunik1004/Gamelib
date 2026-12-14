#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake --wfail build
for file in GamelibTest/*.lean; do
  printf 'Checking %s\n' "$file"
  lake env lean -DwarningAsError=true "$file"
done
