# Use a published proof image

Start with the [one-file proof](../README.md#running-a-proof). This guide covers image selection, repeatable pulls, and the other two interfaces.

## Match the platform and library

Look up the tag and its published architectures on Docker Hub. Intel Linux and Intel Macs use `linux/amd64`. ARM Linux and Apple Silicon use `linux/arm64` when the tag has a native ARM image. If a tag has only AMD64, Docker Desktop on Apple Silicon can use `--platform linux/amd64` for both pull and run. If you require native execution, select a tag with the matching platform. [Published Beam tags](https://hub.docker.com/r/debganguly/lean-beam/tags)

The Lean toolchain and library revisions inside an image are fixed at build time. A nightly can contain just Lean and Beam when there is no matching qualified Mathlib. For a file that imports a specialist library, choose the matching Engine environment. Mounting an entire project over `/opt/beam-project` would hide the image's prepared dependencies. Mount the proof file there, or provide a compatible Lake workspace of your own.

## Pin a digest in CI

Inspect the chosen tag. Copy the top-level `Digest` output, including `sha256:`, into your CI configuration.

```sh
docker buildx imagetools inspect debganguly/lean-beam:lean-4.35.0
```

Use `debganguly/lean-beam@sha256:…` with the **full digest** in place of the tag in the [proof command](../README.md#running-a-proof). For a multi-platform index this pins all listed architectures. A version alias can move when a newer upstream build qualifies. A digest identifies the same content on subsequent pulls.

## Inspect goals with Beam over MCP

Launch the MCP server from your client with stdin open. Use the same `image`, `platform` and file as in the first proof.

```sh
docker run --rm -i --network none --platform "$platform" \
  --mount "type=bind,src=$PWD/MyProof.lean,dst=/opt/beam-project/MyProof.lean,readonly" \
  "$image" lean-beam-mcp
```

Set the tool's project path to `/opt/beam-project`. The file inside the container is `MyProof.lean`. The process waits for the client's protocol messages. The [Beam proof check](../beam/smoke.py) exercises initialization and goal inspection through this interface.

## Send a request to an Engine worker

Sign in to Docker Hub with a credential that can pull `debganguly/eureka-engine`. Choose an image and platform from the [Engine environment guides](https://by-eureka.org/app/docs/environments/index). Set `image` to that image reference and `platform` to its published Linux platform. For a Lean + Mathlib environment:

```sh
docker pull --platform "$platform" "$image"
docker run --rm -i --network none --platform "$platform" "$image" <<'REQUEST'
{"id":"first","tool":"check","args":{"content":"import Mathlib\nexample : 1 + 1 = 2 := by decide"}}
REQUEST
```

The worker prints a `ready` event followed by a response with `id: "first"` and `result.okay: true`. A startup or import failure comes before that result. When checking a candidate against an original statement, use `verify_proof`. [Engine tool reference](https://by-eureka.org/app/docs/tools/index)

## Test native Docker Desktop selection

From this source checkout on a Mac, run `scripts/mac-smoke.sh beam "$image"` for a Beam tag or `scripts/mac-smoke.sh engine "$image"` for an Engine tag. This check uses Docker's default platform. It verifies the selected CPU against the physical Mac and runs positive and negative proof tests. A legacy AMD64-only tag on Apple Silicon cannot pass this **native** check even when its proofs run under emulation. [Docker Desktop workflow](../.github/workflows/mac-desktop.yml)
