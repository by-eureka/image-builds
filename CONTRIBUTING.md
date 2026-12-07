# Contribute to the proof images

Start an issue with the image family, toolchain or environment, platform and expected proof result. For an incorrect guide, include the tag or digest and the step that failed. Update the corresponding guide in the recipe or workflow PR. [Open an issue](https://github.com/by-eureka/image-builds/issues/new)

## Check the release tooling

Run from the checkout root with Python 3:

```sh
python3 -m compileall -q beam engine/docker scripts
python3 -m unittest discover -s tests
```

PRs run the tooling suite on Intel and ARM Linux and macOS. Changes to recipes, release scripts or the native verification workflows also run a Beam and an Engine canary on both Linux architectures. For a specific version, follow [Plan one version](docs/releases.md#plan-one-version). [Build system checks](.github/workflows/check.yml) · [PR proof checks](.github/workflows/pr-proof.yml)

The `unit-coverage` job publishes a per-file statement and branch report for the Python build tooling. It requires full coverage for Beam qualification in `beam/upstream.py` and for release planning, pending builds and promotion in `scripts/plan.py`, `scripts/pending.py` and `scripts/release.py`. The native canaries exercise the built images separately. You can run `lake build` and `lake test` in `engine/lean/` first. Git, the release planner and the Docker build context exclude its local `.lake/` directory.

With Docker running, use `python3 tests/integration/registry.py` to test promotion and rollback. It starts a disposable loopback registry, moves a staging tag between qualification and promotion, checks both platform digests and their attached evidence, and restores the previous release by digest. The x64 Linux PR job runs the same check.

## Update the right source

| Change | Source |
| --- | --- |
| First local proof or client usage | [README](README.md) and [image user guide](docs/use-images.md) |
| Build gates, scheduling or recovery | [Release guide](docs/releases.md) beside the [workflow definitions](.github/workflows) |
| Published list of Beam tags, platforms and digests | [Catalog generator](scripts/overview.py), which reads Docker Hub manifests. The generated Docker Hub overview is the public entry point. |
| Engine environments and compatibility | [Vendored catalog](engine/environments.json) and [worker source revision](engine/SOURCE_COMMIT). The [Engine guides](https://by-eureka.org/app/docs) own the API examples. |

When updating an example, run its successful and failing cases on the named platform. Record native or emulated execution in the PR. For older releases, use the digest from the release summary and the guides at that source revision.
