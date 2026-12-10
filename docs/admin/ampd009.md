# Commissioning work on the Spark

Task branches and worktrees are in [ampd004.md](ampd004.md).

## Default

A development task is done by a local agent on this DGX Spark, in the worktree and on the branch for that task. One task is in play in a worktree. The agent is told the role, the outcome, and the files or formal target it may change.

## Access to LLMs on the Spark

The Spark's services listen on loopback, so access them from another machine through an SSH tunnel. OpenHands Agent Canvas listens on port `3000`; the vLLM OpenAI-compatible API listens on port `8000`. The two ports serve different clients.

From the client machine, forward both ports in one SSH session:

```sh
ssh -N -L 3000:127.0.0.1:3000 -L 8000:127.0.0.1:8000 <user>@spark-95fb
```

Keep the SSH session open while using either service. Replace `<user>` with the Spark login; use the hostname or SSH alias configured for the Spark if `spark-95fb` does not resolve.

### OpenHands

Open `http://127.0.0.1:3000` in a browser on the client machine. OpenHands is already configured to use the vLLM service on the Spark's Docker network, so it does not need to connect through the client's port `8000` tunnel.

### Copilot Chat

[this does not seem to work any more, but the method below for copilot CLI should work]

VS Code Chat can use the Spark model as a custom endpoint. In VS Code, run **Chat: Manage Language Models**, choose **Add Models**, then **Custom Endpoint**. Select **Chat Completions** and configure the endpoint as `http://127.0.0.1:8000/v1/chat/completions`. When prompted for an API key, use `local-llm`; vLLM does not enforce API-key authentication, but the setup expects a value. Set the model ID to the service's current ID from `http://127.0.0.1:8000/v1/models`—currently `qwen3.8-flash-next`—and enable tool calling to use the model in agent mode. Then select the added model in Chat's model picker. After a model switch, update the custom endpoint's model ID to the new `VLLM_SERVED_MODEL_NAME` as described in [amms010.md](amms010.md).

This configures the chat and agent experience, not Copilot inline code completions. Copilot Business or Enterprise administrators may need to enable BYOK for the organization.

### Copilot CLI

Copilot CLI can use the same vLLM endpoint as a custom OpenAI-compatible provider. Keep the SSH tunnel to port `8000` open, then in the client terminal where you will run Copilot CLI set:

```sh
export COPILOT_PROVIDER_BASE_URL=http://127.0.0.1:8000/v1
export COPILOT_PROVIDER_TYPE=openai
export COPILOT_PROVIDER_MODEL_ID=gpt-4.1
export COPILOT_PROVIDER_WIRE_MODEL=qwen3.8-flash-next
export COPILOT_PROVIDER_MAX_PROMPT_TOKENS=467232
export COPILOT_PROVIDER_MAX_OUTPUT_TOKENS=32768
copilot
```

The shell script SPaDE/common/locop.sh invokes copilot after setting up the necessary environment variables for the vLLM endpoint.

Here, `gpt-4.1` is the recognized model profile Copilot CLI uses for its agent configuration; `qwen3.8-flash-next` is the id `/v1/models` reports. Setting only `COPILOT_MODEL` to the served id made this CLI send a custom-tool schema that vLLM rejects. Keep `COPILOT_PROVIDER_MODEL_ID=gpt-4.1` and set `COPILOT_PROVIDER_WIRE_MODEL` to the served id. That pair was tested with a completion and a shell tool call against the previous served model. Leave `COPILOT_PROVIDER_WIRE_API` unset (its default is Chat Completions).

The token limits sum to this model's context of 500000. The output allowance is 32768 so a reasoning pass can finish and still emit a tool call. After a further model switch, set `COPILOT_PROVIDER_WIRE_MODEL` to the ID reported by `/v1/models` and adjust the token limits to that model's configured context. vLLM does not require an API key, so `COPILOT_PROVIDER_API_KEY` can be left unset. Run `copilot help providers` for provider configuration details.

## Grok build

Grok can also be invoked to use the local vLLM.

To access the LLM on the local spark the following entry should be added to the ~/.grok/config.toml file:

```toml
model.spark]
model = "qwen3.8-flash-next"
base_url = "http://127.0.0.1:8000/v1"
name = "Spark vLLM"
api_backend = "chat_completions"
api_key = "local-llm"
stream_tool_calls = false
context_window = 500000
```

This has been done on both the MacBook and the Spark.

To use that model, grok should be invoked thus:

```bash
grok --model spark
```

or for a non-interactive task:

```bash
grok -m spark --single "your task"
```

If this is done on the macbook then the SSH tunnel must be established to forward the local vLLM endpoint from the Spark to the MacBook.
Here's an alternative way to establish the SSH tunnel (omitting port 3000 required by openhands):

```bash
ssh -N -o ExitOnForwardFailure=yes -o ServerAliveInterval=30 -o ServerAliveCountMax=3 -L 8000:127.0.0.1:8000 rbj-spark1
```

## Working relationship: MacBook and Spark

The MacBook is the interactive front end. The Spark is the workplace for development and hosts the resident model ([ampl006.md](ampl006.md)). The GB10's memory is unified, so every process on the Spark shares memory with the model and its KV cache. Interactive work that does not need the Spark's filesystem, containers, or loopback endpoints should run on the MacBook.

Repository state travels between the machines through GitHub only: branches and pull requests. Each machine keeps its own checkout; work started on one is continued or reviewed on the other by fetching the branch.

Do not leave VS Code Remote-SSH connected to the Spark while the model is resident. The remote server it starts is the heaviest avoidable load on the machine: about 2 GiB across two extension hosts was observed while the host was swapping. Editing, diffing and browsing are done in the MacBook's own checkout. Connect to the Spark only when working state must be inspected in place, and close the window afterwards.

On the MacBook side: closing the last remote window shuts the remote server down automatically within a few minutes (it starts with remote auto-shutdown). Set `window.restoreWindows` to `folders` or `none` so VS Code does not reopen a remote window at launch. An agent started in a VS Code remote terminal is a child of the remote server and dies with it: start agent sessions from `ssh` + `tmux` instead, or move one afterwards with `copilot --resume <id>`, which keeps its conversation, model and mode.

Sessions that need the Spark itself — its worktrees, the container, the local endpoints — run there from a plain `ssh` terminal on the MacBook (`ssh <user>@spark-95fb`; the host and keys configured for VS Code Remote-SSH work unchanged). Start or rejoin a tmux session first, `tmux new -A -s dev`, so agents survive dropped connections and laptop sleep; one tmux window per agent session or worktree. Two agents sit well in a terminal:

- `copilot-local` starts Copilot CLI against the resident model, taking the served id from `/v1/models`; no tunnel, since the endpoint is localhost. It replaces the inline `COPILOT_PROVIDER_*` exports above for work on the Spark itself.
- `grok` uses cloud inference; only its client process runs on the Spark.

Editing, diffing and browsing stay in the MacBook's VS Code on the MacBook's checkout; branches and pull requests carry the work between the machines. A terminal agent's footprint is one small process. That, not an IDE server, is the way to hold a session on the Spark.

### tmux in brief

`tmux new -A -s dev` means "give me a tmux session named `dev`": create it if absent (`new -s dev`), attach to it if it already exists (`-A`). The same command therefore works on every visit. The tmux server is a background process independent of any SSH connection, so windows keep running through dropped connections or laptop sleep; reconnect with `ssh` and re-run the command to return to exactly where you left off.

Inside tmux the prefix key is `Ctrl+b` (press it, release, then the key):

| Key | Effect |
| --- | --- |
| `c` / `n` / `p` | new window, next window, previous window |
| `d` | detach — leave everything running, drop back to the SSH shell |
| `[` | scroll back (copy mode; `q` to exit) |

From the shell: `tmux ls` lists sessions, `tmux kill-session -t dev` ends one.

## Cloud models

Grok and Copilot in the cloud are used when a frontier model is likely to do the task better than the local models then available. The project manager applies that test to the task.

Cases that meet it at the start of this arrangement:

- Exploratory philosophy and architecture, and top-level strategy, while local models are not yet carrying those roles.
- Independent review of a pull request into `main` (Copilot code review).
- A bounded coding subcontract that the local models cannot yet finish (Copilot coding agent).

The test is reapplied as local models, including models fine-tuned for [SPaDE](../tlad001.md#spade), become able to hold the role. Admin documents are written by the project manager. That role may be filled in a Grok session while the work is still the liaison itself, and delegated to a local agent when the task is bounded.

## Review into `main`

Work that is to land on `main` is progressed on the task branch in its worktree and submitted as a pull request. Copilot code review is included on that pull request. The principal accepts the merge.

Detail of the review step is in [ampd005.md](ampd005.md). A pull request authored by the Copilot coding agent is reviewed by the principal. Copilot does not independently review a change it authored.

## Specialist subcontracts are GitHub Issues

A bounded specialist task is commissioned as a GitHub Issue. The issue names the role, the outcome, the files or formal target, and the acceptance check. The worker is a local agent, or the Copilot coding agent when the frontier-model test above says so. Copilot delegation, when chosen, follows [ampd001.md](ampd001.md) and [ampd008.md](ampd008.md).

The issue is the record of the subcontract. The worktree is the workplace. The pull request is the review. The issue links the branch.

Exploratory philosophy, architecture, and strategy are developed in conversation and recorded as `tlph`, `tlad`, and `ampl` documents, following [ampd003.md](ampd003.md). They are not opened as Issues in order to be discovered.

GitHub Projects, as in [ampl003.md](ampl003.md), may still group issues. The issue is the unit that is handed to a specialist.

---

Document ID: ampd009
Author: Grok Build (Grok 4.7)
Status: In progress
Chat log: [amcl003.md](amcl003.md)
