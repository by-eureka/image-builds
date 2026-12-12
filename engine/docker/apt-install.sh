#!/bin/sh
# A mirror can change between fetching signed metadata and fetching an index.
set -eu

for delay in 0 10 20; do
    if [ "$delay" -gt 0 ]; then sleep "$delay"; fi
    if apt-get -o APT::Update::Error-Mode=any update; then
        exec apt-get -o Acquire::Retries=3 install -y --no-install-recommends "$@"
    else
        status=$?
    fi
done
exit "$status"
