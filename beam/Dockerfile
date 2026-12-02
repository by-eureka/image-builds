# syntax=docker/dockerfile:1
ARG FLAVOR=mathlib
ARG BASE=ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b
FROM ${BASE} AS build
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git zstd cmake make gcc libc6-dev libgmp-dev && rm -rf /var/lib/apt/lists/*
ARG SDK_URL
ARG SDK_SHA
RUN curl -fsSL --retry 4 "$SDK_URL" -o /tmp/lean.tar.zst && echo "$SDK_SHA  /tmp/lean.tar.zst" | sha256sum -c - && mkdir /opt/lean && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean && rm /tmp/lean.tar.zst
ENV PATH="/opt/lean/bin:${PATH}"
ARG BEAM_SHA
WORKDIR /src
RUN git init -q && git remote add origin https://github.com/leanprover/lean-beam.git && git fetch -q --depth 1 origin "$BEAM_SHA" && git checkout -q --detach FETCH_HEAD && test "$(git rev-parse HEAD)" = "$BEAM_SHA" && cmake -DLEAN_PREFIX=/opt/lean -P scripts/build-toolchain.cmake && cmake -DLEAN_PREFIX=/opt/lean -DPREFIX=/opt/lean -P scripts/install-toolchain.cmake

FROM ${BASE} AS sdk
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates git curl libc6-dev libgmp10 libuv1t64 zstd && rm -rf /var/lib/apt/lists/*
COPY --from=build /opt/lean /opt/lean
ENV PATH="/opt/lean/bin:${PATH}" ELAN_HOME=/opt/elan HOME=/home/ubuntu
ARG TOOLCHAIN
ARG BEAM_SHA
LABEL org.opencontainers.image.source="https://github.com/leanprover/lean-beam" org.opencontainers.image.revision="${BEAM_SHA}" dev.lean.toolchain="${TOOLCHAIN}"
RUN mkdir -p /opt/elan/toolchains /opt/beam-project && ln -s /opt/lean "/opt/elan/toolchains/$(echo "$TOOLCHAIN" | sed 's|/|--|g;s|:|---|g')" && chown ubuntu:ubuntu /opt/beam-project
USER ubuntu
WORKDIR /opt/beam-project
RUN echo "$TOOLCHAIN" > lean-toolchain && printf 'name = "beam_project"\n' > lakefile.toml && lean-beam --version && printf 'example : 1 + 1 = 2 := by decide\n' > Check.lean && lean Check.lean
CMD ["lean-beam", "--version"]

FROM sdk AS mathlib
ARG MATHLIB_SHA
LABEL dev.lean.mathlib.revision="${MATHLIB_SHA}"
RUN printf '\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"\nrev = "%s"\n' "$MATHLIB_SHA" >> lakefile.toml && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update && test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB_SHA" && cmp lean-toolchain .lake/packages/mathlib/lean-toolchain && lake exe cache get && printf 'import Mathlib\nexample (n : Nat) : n + 0 = n := by simp\n' > Check.lean && lake env lean Check.lean && lake setup-file Check.lean >/dev/null && rm -rf "$HOME/.cache/mathlib"

# Lean's language-server watchdog reads the system timezone during an MCP session.
FROM ${FLAVOR} AS runtime
USER root
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends tzdata procps && test -r /etc/localtime && rm -rf /var/lib/apt/lists/*
USER ubuntu
