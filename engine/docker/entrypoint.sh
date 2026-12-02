#!/bin/sh
# Start the engine worker inside an environment image. LEAN_PATH was recorded at build time
# (docker/Dockerfile.env), so no Lake invocation happens in the (read-only) container.
set -eu
if [ -f /project/.engine-lean-path ]; then
    LEAN_PATH=$(cat /project/.engine-lean-path)
    export LEAN_PATH
fi
if [ -z "${ENGINE_IMPORTS:-}" ] && [ -f /project/.engine-imports ]; then
    ENGINE_IMPORTS=$(cat /project/.engine-imports)
    export ENGINE_IMPORTS
fi
exec /opt/engine/engine-worker --name "${ENGINE_NAME:-lean}"
