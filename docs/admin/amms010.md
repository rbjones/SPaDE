# DGX Spark software baseline

This document records the observed software baseline and the next planned capabilities for the development Spark described in [amms009.md](amms009.md). Capabilities are the standard; a recommendation is not an adopted capability until it is installed and verified here. As planned work is completed, update the plan to record the resulting state. The order of work is in [ampl006.md](ampl006.md).

The machine is one NVIDIA GB10 (Grace Blackwell, `sm_121`), `aarch64`, with unified memory of about 121 GiB. The MacBook carries the interactive front end, so the resident local model has first call on this memory; only agent sessions and services run here ([ampd009.md](ampd009.md)). Fine-tuning and focal training are scheduled so that they do not sit on top of a full-size resident model, unless the principal schedules an exception.

## Observed on this machine

Host `spark-95fb`, Ubuntu 24.04.5 LTS, kernel `7.0.0-1019-nvidia`. GPU driver 580.178.04, CUDA toolkit 13.0 (`nvcc` on the path). About 3.4 TiB free on a 3.7 TiB disk.

| Component | State |
| --- | --- |
| Git, Python 3.12, Make, CUDA toolkit | Present. The interactive `python3` is `~/.local/spade-venv/bin/python3`. |
| Host PyTorch | 2.14.1+cu130 in `~/.local/az-venv`, created from `/usr/bin/python3`. A GPU matmul, a convolution, and a one-iteration tic-tac-toe run from `~/git/alphazero-general` completed on the GB10. Details are under [Host PyTorch](#host-pytorch). |
| Docker 29.6.2 and NVIDIA Container Toolkit 1.20.0 | Present. GPU access has been verified in CUDA and vLLM containers. |
| Ollama 0.34.4 | Installed as a user service. Its CUDA backend supports the GB10; it runs on CPU only while another server holds the GPU. See [Ollama on this machine](#ollama-on-this-machine). |
| vLLM | The resident service is vLLM 0.33 in container `vllm`, image `qwen38-flash-dgx:v0.33`, serving `qwen3.8-flash-next`. GPU inference was also verified earlier on vLLM 0.30.0 with `Qwen/Qwen3-32B-AWQ`, NVIDIA `Qwen3.6-35B-A3B-NVFP4`, and OpenAI `gpt-oss-120b`. |
| Additional vLLM checkpoints | Qwen3.8-Flash-Next NVFP4, Qwen3.6, and GPT-OSS are installed locally. The resident model has passed model discovery, a chat completion, and a tool call. |
| OpenHands Agent Canvas | Installed in Docker, bound to `127.0.0.1:3000`, connected to vLLM, and smoke-tested with file and shell tools in an isolated workspace. |
| NVIDIA AI Workbench | Present under `/opt`. Not the workplace. Agents work in git worktrees. |
| Grok Build 1.0.62 | Present, stable channel, commit `1474f9cbdd91`. `~/.local/bin/grok` links to `~/.grok/bin/grok`, which links to `~/.grok/downloads/grok-linux-aarch64`. `~/.grok/auth.json` is present. |
| GitHub CLI, Poly/ML, ProofPower, pandoc, TeX | Not part of the verified LLM stack; see the repository development requirements below. |
| VS Code remote server | Started on demand by Remote-SSH from the MacBook; not part of the baseline. Do not leave it running while the model is resident. |
| `copilot-local` | Helper in `~/.local/bin` that starts Copilot CLI against the resident vLLM service, detecting the served model id from `/v1/models`. The terminal way to hold an agent session on the Spark ([ampd009.md](ampd009.md)). |

## Container for early development

Early development of [SPaDE](../tlad001.md#spade) on the Spark uses a container setup like the one on the MacBook, so GitHub regression tests run in the same environment as that work.

The image is `ghcr.io/rbjones/spade:latest`, built on `ghcr.io/rbjones/pp/proofpower:latest`. ProofPower is in it because, at this stage, it is one of the two ways HOL specifications are checked, before SPaDE can check them. Documentation work does not use the container. GitHub Actions already starts the image on GitHub's runners (`runs-on: ubuntu-latest` in `.github/workflows/copilot-agent-test.yml` and `test-spade-integration.yml`).

ARM images are a separate line from the x64 images. Whether SPaDE development on the Spark runs in a container is still open. The ARM line is there so that it can.

The image-building workflow on the ProofPower fork (`rbjones/pp`, branch `utf8`) is `.github/workflows/build-container.yml`. It publishes `ghcr.io/rbjones/pp/proofpower`. `ci-container.yml` is a different job: it builds ProofPower inside `ubuntu:22.04` and does not publish an image. The ARM copy is `build-container_arm.yml`. It runs on `ubuntu-24.04-arm`, builds `linux/arm64`, and publishes `ghcr.io/rbjones/pp/proofpower_arm`.

The SPaDE ARM copy is `.github/workflows/build-spade-container_arm.yml`. It starts `FROM` `proofpower_arm:latest` and publishes `ghcr.io/rbjones/spade_arm`. The ARM regression is `.github/workflows/SPaDE_integration_arm.yml`. It runs that image on `ubuntu-24.04-arm` and is started by hand. It does not run on pull requests. The x64 workflows, including `SPaDE_integration_2.yml` on pull requests, are unchanged. `.devcontainer/devcontainer.json` still pins `linux/amd64`.

`~/git/pp` on this Spark is still `github.com/robarthan/pp`. It does not contain `build-container.yml`. The ARM ProofPower workflow is on a worktree of the fork at `~/git/pp-fork`, branch `utf8-arm`, and has not been pushed.

The verified GPU-container access does not imply that SPaDE development itself has moved into a container. Documentation work does not use the container, and the development-container workflow remains a separate decision.

## Phase A — work the existing repository

Documentation and administration on this machine do not need the container. The ARM container line has been checked out, so this phase is no longer waiting on it.

| Capability | Requirement |
| --- | --- |
| GitHub from the shell | GitHub CLI (`gh`). Pull requests, workflow dispatch, and the issues in [ampd009.md](ampd009.md) are run from this machine. A Grok session may also reach GitHub through the GitHub MCP server. Local agents and an ordinary shell do not. `gh` is not installed yet. The ARM container line has been checked out, so this install is no longer waiting on that. |
| Python development | A virtual environment with the packages in the repository `requirements.txt` (`flake8`, `mypy`, `pytest`, `mcp`, `fastmcp`, `cryptography`, `yamllint`). |
| Document build | `pandoc` and `pdflatex`, when a document build that needs them is actually run (`docs/tlci001.mkf`). |
| Native C/C++ build | A compiler and CMake are needed only if a native project build is required. The local GPU model server uses vLLM rather than the previously planned `llama.cpp` build. |

## Local model service

The initial plan was to use `llama.cpp` and `llama-server`, following NVIDIA's DGX Spark playbooks.
The initial llama.cpp setup did not use the GB10 GPU; the cause was not established, so we switched to vLLM.”
This records the result on this machine, not a general claim about every `llama.cpp` build. The memory contention described in [Ollama on this machine](#ollama-on-this-machine) is a candidate explanation, untested against that attempt.

The resident service is container `vllm`, image `qwen38-flash-dgx:v0.33`, from the recipe at `~/.local/share/llm-stack/qwen3.8-Flash-DGX` (profile `mtp-fast`). It serves `nvidia/Qwen3.8-Flash-Next-NVFP4` revision `fc694b54fb0174e0913e6adf86691ef85a4ead47`, using the prepared hybrid checkpoint, under the name `qwen3.8-flash-next`. Context is 500000 tokens with YaRN factor 4. The tool parser is `qwen3_coder` and the reasoning parser is `qwen3`. The endpoint listens only on `127.0.0.1:8000` and has no authentication, so it must not be exposed directly to a network. In this clone, `scripts/serve.sh` publishes `127.0.0.1` only; keep that bind if the recipe is updated. The container is also attached to the `local-llm_default` Docker network.

On this machine the service answered `/v1/models`, a chat completion, and a tool call (`add` with arguments `2` and `2`). After this boot the KV cache is 909,509 tokens, and the maximum concurrency for a 500,000-token request is 1.82.

Start or reload it:

```sh
cd ~/.local/share/llm-stack/qwen3.8-Flash-DGX
export HF_CACHE="$HOME/.local/share/llm-stack/models/huggingface"
export PORT=8000 NAME=vllm
export DOCKER_EXTRA='--network local-llm_default'
./flash serve mtp-fast
./flash wait
curl http://127.0.0.1:8000/v1/models
```

Stop it with `NAME=vllm ./flash stop` from that directory. The first load takes several minutes. `./flash start` brings the same container back.

The Compose `serve` profile still runs vLLM 0.30.0 (`local-llm-vllm:0.30.0-harmony`) for the older checkpoints below. It has been verified with PyTorch 2.13.0, CUDA 13.0, and the GB10 (`sm_121`). That image cannot serve Qwen3.8-Flash-Next. Do not start it while container `vllm` is running: both want port 8000 and the GPU. `Qwen/Qwen3-32B-AWQ` remains an installed remote checkpoint rather than a local copy.

```sh
cd ~/.local/share/llm-stack/qwen3.8-Flash-DGX
NAME=vllm ./flash stop
cd ~/.local/share/llm-stack
docker compose --profile serve up -d
```

The older vLLM command enables automatic tool choice. Its tool parser is model-specific: Qwen3.6 uses `hermes`; GPT-OSS requires `openai`. That setup also uses `--enforce-eager`, disabling torch compilation and CUDA graph capture.

Inspect or stop the Compose service:

```sh
curl http://127.0.0.1:8000/v1/models
docker compose --profile serve logs -f vllm
docker compose --profile serve down
```

Ollama remains available for its local API and model-management interface. Its CUDA backend does support the GB10: the distributed `cuda_v13` bundle carries PTX for `sm_121a`, and startup reports the GPU as `library=CUDA compute=12.1`. It nonetheless serves on the CPU while another process holds the GPU, because a second CUDA context cannot be created in the memory the resident model reserves, and Ollama falls back silently when its device probe fails. See [Ollama on this machine](#ollama-on-this-machine). GPU inference for serving is provided by vLLM. Only one heavy model should be resident when GPU memory is needed for other work. A medium model may be resident alongside a small one, and that pairing is the exception the rule allows; see [ampl009.md](ampl009.md) §Occupancy and promotion rules.

### Ollama on this machine

Installed at `~/.local/ollama`, with the binary linked from `~/.local/bin/ollama` and a user service on `127.0.0.1:11434` whose model store is `~/.local/share/llm-stack/models/ollama`. The store is empty.

The reason it is described as CPU-only in older notes is a log line from the first boot:

```
skipping CUDA device — compute capability not in compiled architectures  cc=1210 archs="[500 … 1000 1200]"
```

That line is the CUDA **12** bundle, correctly rejected: its architectures stop at `sm_120a`, and the GB10 is compute capability 12.1. The probe then tries the CUDA 13 bundle, and the same startup reports `inference compute … library=CUDA compute=12.1 name=CUDA0 description="NVIDIA GB10"`. Confirmed by inspection: `cuobjdump --list-ptx` on `~/.local/ollama/lib/ollama/cuda_v13/libggml-cuda.so` lists `sm_121a` among its targets. The distribution is therefore capable of GPU inference here, and earlier notes saying it "does not support CUDA on this GPU" were wrong.

What stops it is memory, not kernels. With the resident vLLM model up, the container holds about 104 GiB set at `--gpu-memory-utilization 0.80` with an explicit KV allocation near 13 GiB, and any attempt to use the GPU from elsewhere fails. Measured on 12 December 2026:

- `llama-server --list-devices` against the CUDA 13 bundle aborts with `CUDA error: out of memory`; Ollama logs `failure during llama-server GPU discovery` and selects `id=cpu`. A model loaded at that point reports `100% CPU` in `ollama ps`.
- Setting `OLLAMA_LLM_LIBRARY=cuda_v13` changes nothing: same abort, same fallback.
- The same failure appears outside Ollama. In the host PyTorch environment, `torch.cuda.is_available()` is true and the device name reads correctly, then a `torch.zeros(1024, device='cuda')` raises `CUDA error: out of memory`, with the driver logging `CUDA_ERROR_OUT_OF_MEMORY from cuDevicePrimaryCtxRetain`. Eight kilobytes is enough to fail.

So the obstacle is the primary-context allocation against an exhausted budget, shared with any second GPU process, and not a property of the Ollama build. Forcing CUDA device visibility or an explicit `num_gpu` does not bypass it.

**Not yet tested, and it is the test that settles the question.** Stop the vLLM container, pull a small model, and check `ollama ps`. If it reports GPU, Ollama is a usable L1 supervisor path and an alternative engine for the medium slot, and it earns its place by measurement. If it still reports CPU, the cause is something else and the finding is that much more interesting. Until that run happens, Ollama's GPU path on this machine is capable and unproven, which is the accurate status: it is not excluded for lack of support, and it is not adopted for lack of a test.

Two notes for whoever runs it. Ollama and vLLM contend for one GPU, so the test needs the serving model stopped, which means the interactive endpoint is down for its duration. And benchmarks elsewhere report vLLM ahead of the llama.cpp engine on throughput and concurrency, with Ollama defaulting to a single parallel slot; those are third-party numbers, not measurements here, and the release moves fast. Check the current version and re-measure rather than trusting either claim.

## Additional local checkpoints

The resident Qwen3.8 checkpoint is in the Hugging Face cache `~/.local/share/llm-stack/models/huggingface/hub/models--nvidia--Qwen3.8-Flash-Next-NVFP4`, snapshot `fc694b54fb0174e0913e6adf86691ef85a4ead47`, with the hybrid layout in the sibling directory whose name ends `-fp8hybrid`. Those weights are under the NVIDIA Open Model License and the Qwen Community License.

The older GPU-serving checkpoints below are stored under `~/.local/share/llm-stack/models/checkpoints/`. They were downloaded from their public Hugging Face repositories at the immutable revisions shown. They are not Ollama models: keeping them in the vLLM model volume serves them through the engine that runs here, and lets one server hold the GPU reservation. See [Ollama on this machine](#ollama-on-this-machine).

| Model | Local directory | Revision | Stored serving weights |
| --- | --- | --- | --- |
| NVIDIA `Qwen3.6-35B-A3B-NVFP4` | `qwen3.6-35b-a3b-nvfp4` | `1355db6a052410cfd62085d94b58866fd0f2c3c5` | NVFP4, about 22 GiB |
| OpenAI `gpt-oss-120b` | `gpt-oss-120b` | `b5c939de8f754692c1647ca79fbf85e8c1e70f8a` | MXFP4, about 61 GiB |

The GPT-OSS directory deliberately excludes the repository's `original/` and `metal/` alternative weight copies. vLLM uses the top-level safetensors weights, so retaining those copies would consume a further approximately 136 GiB without helping this service.

Do not load either model alongside another resident model. The current local image, `local-llm-vllm:0.30.0-harmony`, derives from the pinned vLLM image through `Dockerfile.serve`. It replaces `openai-harmony` 0.0.8 with `oss-harmony` 0.0.11: the former cannot load the Harmony vocabulary on this ARM64 host, while the latter embeds it. Rebuild this local image when its Dockerfile or the pinned base image changes.

To switch the model used by a direct OpenAI-API client such as Copilot, edit `~/.local/share/llm-stack/.env` to one of these complete configurations. The service has one model at a time; clients should use the `VLLM_SERVED_MODEL_NAME` value (or inspect `/v1/models`) after the service returns.

A switch meant to be routine, as the workload-driven schedule in [ampl009.md](ampl009.md) requires, should keep `VLLM_SERVED_MODEL_NAME` fixed so clients address the same name before and after. Only the name is stable: the rest of the target checkpoint's configuration (tool-call parser, context limit, memory cap) must be applied with it, and client token budgets adjusted to the new context. The per-client re-pointing described in [ampd009.md](ampd009.md) is then needed only when two models are resident at once, which the small supervisory model does by holding its own port.

```dotenv
# NVIDIA Qwen3.6-35B-A3B-NVFP4
VLLM_MODEL=/models/checkpoints/qwen3.6-35b-a3b-nvfp4
VLLM_SERVED_MODEL_NAME=qwen3.6-35b-a3b-nvfp4
VLLM_MAX_MODEL_LEN=16384
VLLM_GPU_MEMORY_UTILIZATION=0.70
VLLM_TOOL_CALL_PARSER=hermes
```

```dotenv
# OpenAI GPT-OSS-120B
VLLM_MODEL=/models/checkpoints/gpt-oss-120b
VLLM_SERVED_MODEL_NAME=gpt-oss-120b
VLLM_MAX_MODEL_LEN=8192
VLLM_GPU_MEMORY_UTILIZATION=0.70
VLLM_TOOL_CALL_PARSER=openai
```

```dotenv
# Original Qwen3-32B-AWQ service
VLLM_MODEL=Qwen/Qwen3-32B-AWQ
VLLM_SERVED_MODEL_NAME=local-llm
VLLM_MAX_MODEL_LEN=32768
VLLM_GPU_MEMORY_UTILIZATION=0.88
VLLM_TOOL_CALL_PARSER=hermes
```

Then rebuild if needed and recreate the service:

```sh
cd ~/.local/share/llm-stack
docker compose --profile serve up -d --build --force-recreate
curl http://127.0.0.1:8000/v1/models
```

This stops the previous model. Allow GPT-OSS several minutes to load its 61 GiB checkpoint. Its tested settings load approximately 66 GiB of weights and reserve approximately 19 GiB for its KV cache; the 70% memory cap leaves host headroom on the 121 GiB unified-memory machine. GPT-OSS responses include a reasoning channel, so `max_tokens` must allow for both reasoning and visible output.

Basic tests on this machine used a 16k-context Qwen3.6 service with `enable_thinking: false`, which returned `Qwen test passed`, and an 8k-context GPT-OSS service with `reasoning_effort: low`, which returned `4` to a single-number arithmetic request. Both tests used `POST /v1/chat/completions` through the loopback OpenAI-compatible API.

## Local agent harness

OpenHands Agent Canvas is installed from the pinned image `ghcr.io/openhands/agent-canvas@sha256:ad0829a7082a71ddfd2d16c1fae5a2172e4ca5a34eba7f03b69bd5b9b1bc54d7`. It is published only on `127.0.0.1:3000`. Its persistent settings and conversations are in `~/.local/share/openhands/state/`; the only mounted workspace is `~/.local/share/openhands/workspace/`, available inside the agent container as `/projects`. The Docker container is not privileged and has no Docker socket mount.

The container joins the `local-llm_default` Docker network, allowing it to reach vLLM at `http://vllm:8000/v1` while vLLM remains bound to host loopback. In OpenHands Advanced model settings, use `openai/` followed by the active served model id (now `openai/qwen3.8-flash-next`), that base URL, and the placeholder API key `local-llm` (vLLM has no API-key authentication configured). The stored OpenHands setting still has to be switched off `openai/gpt-oss-120b`. Do not expose the unauthenticated vLLM service on a network interface.

The container runs as UID 10001. The state and workspace directories are owned by UID 10001 and shared with host group 1000 so the host user can inspect generated files. Files created by the agent may be mode 600; use `docker exec -u 0 openhands-canvas chmod 640 /projects/<file>` when host read access to an individual result is needed.

The installation was tested with the `local-llm` profile: OpenHands created `/projects/smoke-test.txt`, ran `pwd && cat /projects/smoke-test.txt`, and reported exit status 0. The host independently verified the file contents. Anonymous usage telemetry is disabled. For each real task, mount only the intended workspace, state its outcome and validation, inspect the resulting diff, and run the project's checks before accepting changes. Configure Qwen's chat template and non-thinking/tool-use settings, and retain the context limit configured for the active model.

## Assessing a HOL fine-tune

The `tune` Compose profile defines a separate image based on the verified ARM64 vLLM image, with `accelerate`, `datasets`, `peft`, and `trl`. Build it only when tuning work is to begin. Put datasets in `~/.local/share/llm-stack/data/` and outputs in `~/.local/share/llm-stack/output/`.

```sh
cd ~/.local/share/llm-stack
docker compose --profile tune build tune
docker compose --profile tune run --rm tune
```

The options for a run, and the preliminary recommendation for a specification model and an MCP model, are in [ampl007.md](ampl007.md). The profile has not been built. A run is commissioned only after a trial of an existing model has shown a gap. Before selecting a trainer or updating the pinned vLLM image, verify GPU support on `sm_121` and run a completion request. The host wheel recorded in [Host PyTorch](#host-pytorch) has run GPU compute on this GB10, and its published architectures stop at `sm_120`. That does not clear a change to the pinned vLLM image.

## Later model kinds

Two further kinds of model come after the first roles. They use the same server. Only one heavy model is resident during a task.

| Kind | Job |
| --- | --- |
| Specification model | Writes formal specifications of SPaDE and its subsystems while the first prototypes are being developed. At this stage those specifications are checked in the ProofPower container. The architectural trial is the first use of this kind. |
| MCP model | Talks to SPaDE through the MCP interface, in abstract syntax as JSON, and carries the theory hierarchy forward inside SPaDE repositories. SPaDE does not take concrete syntax. |

The tested OpenHands installation is suitable for initial local trials. The preliminary recommendation for tuning a specification model and an MCP model is in [ampl007.md](ampl007.md).

## Host PyTorch

`~/git/alphazero-general` trains on the host, outside the vLLM container and outside the SPaDE virtual environment. Invoke `~/.local/az-venv/bin/python`. That environment was created from `/usr/bin/python3` (3.12.3). PyTorch came from the CUDA 13.0 wheel index, `https://download.pytorch.org/whl/cu130`.

| Package | Version |
| --- | --- |
| torch | 2.14.1+cu130 |
| numpy | 2.5.4 |
| Cython | 3.3.1 |
| tensorboardX | 2.6.5 |
| tqdm | 4.70.1 |

`tensorboard` and `PySide6`, both named in that repository's `requirements.txt`, are not installed. The GUI is not part of this baseline.

The wheel's compiled architectures are `sm_80`, `sm_90`, `sm_100`, `sm_110`, and `sm_120`. This GPU is `sm_121`. On this machine a 256×256 matmul and a convolution finished on the device, and the training step below used the GPU.

`python3.12-dev` is not installed as a system package. The headers from Ubuntu `python3.12-dev` and `libpython3.12-dev` 3.12.3-1ubuntu0.17 are unpacked at `~/.local/python3.12-dev`. A Cython build sets:

```sh
export C_INCLUDE_PATH="$HOME/.local/python3.12-dev/include:$HOME/.local/python3.12-dev/include/python3.12"
export CFLAGS="-I$HOME/.local/python3.12-dev/include -I$HOME/.local/python3.12-dev/include/python3.12"
```

pyximport caches built extensions under `~/.pyxbld`. With those flags, Connect4 and the trainer imported. One tic-tac-toe iteration completed self-play, a GPU training step, and a four-game match against the repository's raw Monte Carlo tree-search baseline, and wrote iteration checkpoints. Those checkpoints are not part of this baseline. The run checks the machine.

Do not install these packages into `~/.local/spade-venv`.

## Deferred

Focal training stays uninstalled until layered [perfect information spaces](../tlad001.md#perfect-information-space) are ready to run continuously. The host environment in [Host PyTorch](#host-pytorch) runs the existing AlphaZero-general games only. A single-Spark pretraining stack is out of scope. Node is not required by the repository as it stands.

## Configuration and maintenance

The local stack configuration is in `~/.local/share/llm-stack/`; user data, datasets, and generated output remain outside the SPaDE worktree. Copy `.env.example` to `.env` before changing the model, port, context length, or GPU memory allocation. Keep `.env` permissions restricted, and provide any Hugging Face token locally rather than adding it to the repository.

The vLLM image is pinned by digest. Before changing that digest, rerun the GPU probe and a completion request to confirm GB10 support. The complete local-stack usage notes are maintained in `~/.local/share/llm-stack/README.md`.

## Unsloth

The following software required for fine-tuning with sloth:

- nvidia-cuda-toolkit

This came in at version 12.0.140, so I'm instructed to install in an NVIDIA PyTorch container that includes CUDA 13.

```sh
docker pull nvcr.io/nvidia/pytorch:25.11-py3
docker run --gpus all --ulimit memlock=-1 -it --ulimit stack=67108864 \
  --entrypoint /usr/bin/bash --rm nvcr.io/nvidia/pytorch:25.11-py3
```

Install sloth and its dependencies inside the container:

```sh
pip install transformers peft hf_transfer "datasets==4.3.0" "trl==0.26.1"
pip install --no-deps unsloth unsloth_zoo bitsandbytes
```

To get container ids:

```sh
docker ps -a
```


To get back into the container:

```sh
docker run --gpus all --ulimit memlock=-1 -it --ulimit stack=67108864 \
  --entrypoint /usr/bin/bash --rm unsloth-spark:local
```

The -rm means that any changes are not saved.

To save changes made in the container, remove the `--rm` flag and optionally mount a local directory to persist data:

```sh
docker run --gpus all --ulimit memlock=-1 -it --ulimit stack=67108864 \
  --entrypoint /usr/bin/bash -v $HOME/.local/share/llm-stack:/root/.local/share/llm-stack unsloth-spark:local
```

## Memory Management

Troubleshooting

Note

DGX Spark uses a Unified Memory Architecture (UMA), which enables dynamic memory sharing between the GPU and CPU. With many applications still updating to take advantage of UMA, you may encounter memory issues even when within the memory capacity of DGX Spark. If that happens, manually flush the buffer cache with:

```sh
sudo sh -c 'sync; echo 3 > /proc/sys/vm/drop_caches'
```


Document ID: amms010
Primary authors: Grok Build (Grok 4.7); GitHub Copilot CLI (GPT-5.6 Terra)
Status: In progress
Chat log: [amcl003.md](amcl003.md)
