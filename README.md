<p align="center">
  <img src="https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/gmod-glua-ls.png" width="128" alt="Garry's Mod Language Server icon">
</p>

<h1 align="center">Garry's Mod Language Server</h1>

<p align="center">
  Language Server for Garry's Mod Lua (gLua), written in Rust.
</p>

<p align="center" style="margin:5px;">
  <a href="https://marketplace.visualstudio.com/items?itemName=Pollux.gmod-glua-ls">
    <img src="https://img.shields.io/badge/View%20on-VS%20Code-007ACC?style=for-the-badge&logo=data:image/svg+xml;base64,PHN2ZyByb2xlPSJpbWciIHZpZXdCb3g9IjAgMCAyNCAyNCIgeG1sbnM9Imh0dHA6Ly93d3cudzMub3JnLzIwMDAvc3ZnIj48dGl0bGU+VmlzdWFsIFN0dWRpbyBDb2RlPC90aXRsZT48cGF0aCBmaWxsPSd3aGl0ZScgZD0iTTIzLjE1IDIuNTg3TDE4LjIxLjIxYTEuNDk0IDEuNDk0IDAgMCAwLTEuNzA1LjI5bC05LjQ2IDguNjMtNC4xMi0zLjEyOGEuOTk5Ljk5OSAwIDAgMC0xLjI3Ni4wNTdMLjMyNyA3LjI2MUExIDEgMCAwIDAgLjMyNiA4Ljc0TDMuODk5IDEyIC4zMjYgMTUuMjZhMSAxIDAgMCAwIC4wMDEgMS40NzlMMS42NSAxNy45NGEuOTk5Ljk5OSAwIDAgMCAxLjI3Ni4wNTdsNC4xMi0zLjEyOCA5LjQ2IDguNjNhMS40OTIgMS40OTIgMCAwIDAgMS43MDQuMjlsNC45NDItMi4zNzdBMS41IDEuNSAwIDAgMCAyNCAyMC4wNlYzLjkzOWExLjUgMS41IDAgMCAwLS44NS0xLjM1MnptLTUuMTQ2IDE0Ljg2MUwxMC44MjYgMTJsNy4xNzgtNS40NDh2MTAuODk2eiIvPjwvc3ZnPg==" alt="View on VS Code Marketplace">
  </a>
  <a href="https://open-vsx.org/extension/Pollux/gmod-glua-ls">
    <img src="https://img.shields.io/badge/View%20on-Open%20VSX-C160EF?style=for-the-badge&logo=data:image/svg+xml;base64,PHN2ZyByb2xlPSJpbWciIHZpZXdCb3g9IjAgMCAxMTAgMTMxIiB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciPjx0aXRsZT5PcGVuIFZTWDwvdGl0bGU+PHBhdGggZmlsbD0nd2hpdGUnIGQ9Ik0zMCA0NC4yTDUyLjYgNUg3LjN6TTQuNiA4OC41aDQ1LjNMMjcuMiA0OS40em01MSAwbDIyLjYgMzkuMiAyMi42LTM5LjJ6Ii8+PHBhdGggZmlsbD0nd2hpdGUnIGQ9Ik01Mi42IDVMMzAgNDQuMmg0NS4yek0yNy4yIDQ5LjRsMjIuNyAzOS4xIDIyLjYtMzkuMXptNTEgMEw1NS42IDg4LjVoNDUuMnoiLz48L3N2Zz4=" alt="View on Open VSX Registry">
  </a>
</p>

<p align="center" style="margin:0; padding:0;">
  <!-- Extension Stable -->
  <a href="https://github.com/Pollux12/vscode-gmod-glua-ls/releases">
    <img src="https://img.shields.io/github/v/release/Pollux12/vscode-gmod-glua-ls?style=flat-square&label=VSCode%20%5BStable%5D&logo=data:image/svg+xml;base64,PHN2ZyByb2xlPSJpbWciIHZpZXdCb3g9IjAgMCAyNCAyNCIgeG1sbnM9Imh0dHA6Ly93d3cudzMub3JnLzIwMDAvc3ZnIj48dGl0bGU+VmlzdWFsIFN0dWRpbyBDb2RlPC90aXRsZT48cGF0aCBmaWxsPSd3aGl0ZScgZD0iTTIzLjE1IDIuNTg3TDE4LjIxLjIxYTEuNDk0IDEuNDk0IDAgMCAwLTEuNzA1LjI5bC05LjQ2IDguNjMtNC4xMi0zLjEyOGEuOTk5Ljk5OSAwIDAgMC0xLjI3Ni4wNTdMLjMyNyA3LjI2MUExIDEgMCAwIDAgLjMyNiA4Ljc0TDMuODk5IDEyIC4zMjYgMTUuMjZhMSAxIDAgMCAwIC4wMDEgMS40NzlMMS42NSAxNy45NGEuOTk5Ljk5OSAwIDAgMCAxLjI3Ni4wNTdsNC4xMi0zLjEyOCA5LjQ2IDguNjNhMS40OTIgMS40OTIgMCAwIDAgMS43MDQuMjlsNC45NDItMi4zNzdBMS41IDEuNSAwIDAgMCAyNCAyMC4wNlYzLjkzOWExLjUgMS41IDAgMCAwLS44NS0xLjM1MnptLTUuMTQ2IDE0Ljg2MUwxMC44MjYgMTJsNy4xNzgtNS40NDh2MTAuODk2eiIvPjwvc3ZnPg==&color=007ACC" alt="VSCode Extension Stable">
  </a>
  <!-- Extension Pre-Release (Recommended) -->
  <a href="https://github.com/Pollux12/vscode-gmod-glua-ls/releases">
    <img src="https://img.shields.io/github/v/release/Pollux12/vscode-gmod-glua-ls?style=flat-square&include_prereleases&label=VSCode%20%5BPre-Release%5D&logo=data:image/svg+xml;base64,PHN2ZyByb2xlPSJpbWciIHZpZXdCb3g9IjAgMCAyNCAyNCIgeG1sbnM9Imh0dHA6Ly93d3cudzMub3JnLzIwMDAvc3ZnIj48dGl0bGU+VmlzdWFsIFN0dWRpbyBDb2RlPC90aXRsZT48cGF0aCBmaWxsPSd3aGl0ZScgZD0iTTIzLjE1IDIuNTg3TDE4LjIxLjIxYTEuNDk0IDEuNDk0IDAgMCAwLTEuNzA1LjI5bC05LjQ2IDguNjMtNC4xMi0zLjEyOGEuOTk5Ljk5OSAwIDAgMC0xLjI3Ni4wNTdMLjMyNyA3LjI2MUExIDEgMCAwIDAgLjMyNiA4Ljc0TDMuODk5IDEyIC4zMjYgMTUuMjZhMSAxIDAgMCAwIC4wMDEgMS40NzlMMS42NSAxNy45NGEuOTk5Ljk5OSAwIDAgMCAxLjI3Ni4wNTdsNC4xMi0zLjEyOCA5LjQ2IDguNjNhMS40OTIgMS40OTIgMCAwIDAgMS43MDQuMjlsNC45NDItMi4zNzdBMS41IDEuNSAwIDAgMCAyNCAyMC4wNlYzLjkzOWExLjUgMS41IDAgMCAwLS44NS0xLjM1MnptLTUuMTQ2IDE0Ljg2MUwxMC44MjYgMTJsNy4xNzgtNS40NDh2MTAuODk2eiIvPjwvc3ZnPg==&color=F7B93E" alt="VSCode Extension Pre-Release">
  </a>
  <!-- VSCode extension source -->
  <a href="https://github.com/Pollux12/vscode-gmod-glua-ls">
    <img src="https://img.shields.io/github/v/release/Pollux12/vscode-gmod-glua-ls?style=flat-square&include_prereleases&label=VSCode&logo=github&logoColor=white&color=181717" alt="VSCode extension version">
  </a>
  <br>
  <!-- Documentation -->
  <a href="https://gluals.arnux.net/">
    <img src="https://img.shields.io/badge/Docs-gluals.arnux.net-007ACC?style=flat-square&logo=mintlify&logoColor=white" alt="Documentation">
  </a>
  <!-- Annotations -->
  <a href="https://github.com/Pollux12/annotations-gmod-glua-ls/tree/gluals-annotations">
    <img src="https://img.shields.io/github/last-commit/Pollux12/annotations-gmod-glua-ls/gluals-annotations?style=flat-square&label=Annotations&logo=github&logoColor=white&color=181717" alt="GMod Annotations">
  </a>
  <!-- Issues -->
  <a href="https://github.com/Pollux12/gmod-glua-ls/issues">
    <img src="https://img.shields.io/badge/Issues-GitHub-181717?style=flat-square&logo=github&logoColor=white" alt="GitHub Issues">
  </a>
</p>

<p align="center">
  <video src="https://github.com/user-attachments/assets/a60c55ed-2d9d-4536-8ecd-c12a62593b65" poster="https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/poster.png" controls muted width="100%">
    <a href="https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/hero.mp4">
      <img src="https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/poster.png" alt="Feature overview video" width="100%">
    </a>
  </video>
</p>

## Install

### VS Code

- [VS Code Marketplace](https://marketplace.visualstudio.com/items?itemName=Pollux.gmod-glua-ls)
- [Open VSX](https://open-vsx.org/extension/Pollux/gmod-glua-ls)

### Standalone language server

- [Latest stable release](https://github.com/Pollux12/gmod-glua-ls/releases/latest)
- [Pre-releases](https://github.com/Pollux12/gmod-glua-ls/releases?q=prerelease%3Atrue)

> [!IMPORTANT]
> This is an early release. There may be some minor bugs, please report any issues you run into! You should be able to resolve most issues via the config system (e.g. disabling diagnostics or changing folder paths).
> >
> Report bugs or suggest features here: https://github.com/Pollux12/gmod-glua-ls/issues
>
> macOS support is currently experimental, expect issues!

## Core language server

Contains everything you'd expect from a language server.

- Completion
- Signature help
- Hover documentation
- Type inference
- Diagnostics
- Quick fixes
- Go to Definition
- Go to Implementation
- Find References
- Call hierarchy
- Document symbols
- Workspace symbol search
- Document links
- Symbol rename
- Document and range formatting
- Code folding
- Selection ranges
- Semantic highlighting
- Symbol highlighting
- Inlay hints
- Code Lens

![Completion and hover](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/completion-hover.gif)

![Completion with documentation](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/completion-docs.png)

## Realm awareness

GLuaLS automatically detects realms for files and scopes.

- Per-file and per-scope realm inference
- Wrong-realm diagnostics
- Realm badges on all functions
- `@realm` overrides

![Realm awareness](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/realm-check.gif)

## Network validation

GLuaLS links the code that sends and receives each network message.

- Net message completion and hover (names and send/receive pairs)
- Net send/receive type detection
- Net diagnostics for incorrect usage and mismatched senders and receivers
- Cross-file message references
- `net` wrapper detection

![Net message validation](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/net-messages.gif)

![Net read completion](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/net-read-completion.png)

## Hooks and plugins

GLuaLS automatically detects hooks, including plugin hooks in gamemodes such as Helix.

- Hook completion and hover
- Callback parameter inference
- `@hook` annotations
- Helix-style and custom plugin support

![Hook completion](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/hooks.gif)

![Hook documentation](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/hook-completion.png)

![Plugin hook completion](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/helix-plugin-completion.png)

## Scripted classes and references

GLuaLS detects entities and other scripted classes, including custom classes, from folder layouts or registration functions.

For example, if your gamemode defines items in specific folders, GLuaLS can recognise those files as classes.

- Scripted class detection (including inheritance)
- Metatable detection
- VGUI detection
- Dynamic entity, class and metatable fields
- `NetworkVar` member inference
- `AccessorFunc` member inference
- Generated member completion
- Generated member references
- Class Explorer
- Class templates

![Class explorer](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/scripted-classes.gif)

![NetworkVar references](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/networkvars-references.gif)

![Find references](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/find-references.png)

## Advanced Debugger

The integrated debugger supports both server and client. Set breakpoints to pause execution, then inspect or edit variables.

- Server and client debugging
- Debugger setup wizard
- Conditional breakpoints
- Breakpoint hit counts
- Stepping
- Variable editing
- Server logpoints
- Lua execution
- Console commands
- Server-side Lua reload

![Debugger](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/debugger.gif)

- Entity Explorer
- Entity search and filters
- Entity tables and NetworkVars
- Entity value editing

![Entity explorer](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/entity-explorer.gif)

- Runtime error history
- Error grouping and counts
- Stack trace navigation
- Pause on error

![Runtime errors](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/runtime-errors.gif)

![Runtime error and matching diagnostic](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/runtime-errors.png)

## AI agents (MCP)

The extension exposes language server and debugger tools to AI agents via MCP. The integration requires the extension and debugger, works server-side, and can run alongside a client-side MCP server.

- Opt-in localhost MCP
- [MCP setup command](https://gluals.arnux.net/debugger/ai-agents)
- Server debugger auto-attach
- Breakpoint and stepping tools
- Logpoints and function traces
- Lua execution
- Console commands
- Code execution toggle
- Console and error logs
- Diagnostics and symbol lookup

## Configuration and formatting

- Settings panel
- Shared `.gluarc.json`
- Diagnostic severity overrides
- Formatting presets (such as CFC)
- EditorConfig support
- External formatters
- Selection formatting
- Minimal-diff formatting

![Settings panel](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/settings-panel.png)

![Settings panel formatter options](https://raw.githubusercontent.com/Pollux12/gmod-glua-ls/refs/heads/main/docs/mintlify/images/showcase/settings-formatter.gif)

## Workspace support

- Addon and gamemode detection
- Base gamemode detection
- Active gamemode selection
- Multi-root workspaces
- Layered settings
- External libraries
- Workspace exclusions
- Lua path completion
- File-move path updates
- Annotation and debugger updater



Documentation is available at: https://gluals.arnux.net/

---

## Troubleshooting

This extension adds a dedicated `glua` language. Make sure this is set for any Garry's Mod Lua files in the bottom right of VSCode (language selection). The extension will offer to do this if it detects a Garry's Mod file open without it being set to `glua`. The extension "GLua Enhanced" will conflict due to it also adding this language.

The debugger is only designed to be used on local development servers, please do not install the binary module on production servers. `gm_rdb` only accepts localhost connections by default. If you need remote attach, start Garry's Mod or SRCDS with `-rdb_allow_remote`. `rdb.activate(...)` keeps the server running by default. If you want it to pause on the next hook event instead, add `-rdb_pause_on_activate`. This extension has only been tested with VSCode and may not work with forks.

This extension is primarily designed and tested for addon and/or gamemode development setup within an SRCDS server. If you're doing something outside of this structure, some features may not work or may require manual configuration. The extension currently expects each added workspace folder root to be within either `garrysmod/addons` or `garrysmod/gamemodes`. If you need to edit multiple folders at the same time (such as gamemode alongside addons), I'd recommend adding each individual gamemode or addon as a folder within a [multi-root workspace,](https://code.visualstudio.com/docs/editing/workspaces/multi-root-workspaces) rather than opening the entire garrysmod folder within VSCode.

If you have any advanced configuration (e.g. not using standard Garry's Mod folder structure) that seems to not work, please create an issue that details what your structure looks like, so that I can add support for it via the configuration system.

## Other Editors

Any LSP-compatible editor can use this repository's `glua_ls` binary directly.

Install from Cargo:

```bash
cargo install glua_ls glua_check
```

Or build from source:

```bash
git clone https://github.com/Pollux12/gmod-glua-ls.git
cd gmod-glua-ls
cargo build --release
```

Binary location: `target/release/glua_ls` (or `glua_ls.exe` on Windows)

You can also point the EmmyLua vscode extension at the `glua_ls` binary if you only want the language server portion, although this is not recommended.

Download and extract the GMod annotations branch that matches your GLuaLS release: [stable](https://github.com/Pollux12/annotations-gmod-glua-ls/tree/gluals-annotations) or [pre-release](https://github.com/Pollux12/annotations-gmod-glua-ls/tree/gluals-annotations-prerelease). Then configure your editor to launch the server with:

```sh
glua_ls --gmod-annotations-path "/path/to/annotations"
```

---

This project started as hard fork of [EmmyLua Analyzer Rust](https://github.com/CppCXY/emmylua-analyzer-rust), but has had significant changes since to make it work well with Garry's Mod.
Some features are based on my [LuaLS plugin](https://github.com/Pollux12/gmod-luals-addon).
