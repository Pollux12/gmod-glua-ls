#!/usr/bin/env bash
# Validation tiers (see AGENTS.md):
#   change  before each commit, on the vehicle base              (~2-3 min)
#   step    at the end of a task, on CityRP                       (~6-8 min)
#   phase   at a phase exit: both tiers plus sweeps and suites    (~15 min)
# usage: tools/validate.sh change|step|phase
# Env: GLUALS_ANNOTATIONS, GLUALS_VB (change, phase), GLUALS_CITYRP (step, phase),
#      GLUALS_GAMEMODES (phase: a folder of gamemodes), VALIDATE_REF (optional
#      folder with vb.json / cityrp.json glua_check references to diff against),
#      CHECK_CACHE=1 (adds cache check mode), CHECK_QUERY=1 (adds query check
#      mode), SKIP_BUILD=1, VALIDATE_OUT,
#      VALIDATE_BIN (folder of prebuilt binaries; implies SKIP_BUILD).
# Exits 0 for PASS, 1 for FAIL, and 2 for REVIEW REQUIRED (valid parent diffs only).
# Logs and summary.json go to VALIDATE_OUT (default target/validate/<tier>).
set -u
TIER=${1:?usage: validate.sh change|step|phase}
case "$TIER" in change|step|phase) ;; *) echo "usage: validate.sh change|step|phase" >&2; exit 1 ;; esac
REPO=$(cd "$(dirname "$0")/.." && pwd)
OUT=${VALIDATE_OUT:-$REPO/target/validate/$TIER}
REL=${VALIDATE_BIN:-$REPO/target/release}
X=""; [ -f "$REL/glua_ls.exe" ] || [ "${OS:-}" = "Windows_NT" ] && X=".exe"
ANN=${GLUALS_ANNOTATIONS:-}
if ! mkdir -p "$OUT"; then echo "cannot create validation output: $OUT" >&2; exit 1; fi
if ! OUT=$(cd "$OUT" && pwd); then echo "cannot access validation output: $OUT" >&2; exit 1; fi
cd "$REPO" || exit 1
FAILED=0
REVIEW=0
START=$(date +%s)
RESULTS="$OUT/.validate-results.jsonl"
if ! : > "$RESULTS"; then echo "cannot write validation results: $RESULTS" >&2; exit 1; fi
if ! rm -f "$OUT/summary.json"; then echo "cannot remove stale summary: $OUT/summary.json" >&2; exit 1; fi

reset_step() {
  STEP_REVIEW=0
  STEP_ADDED=0
  STEP_REMOVED=0
  STEP_DIFFERENCES=0
  STEP_COMPARISON=not_applicable
  STEP_REFERENCE=""
  STEP_REASON=""
  STEP_CHECK_STATUS=""
  STEP_DIFF_STATUS=""
  STEP_CHECK_LOG=""
  STEP_OUTPUT=""
  STEP_DETAIL=""
}
reset_step

record() { # name outcome raw-status duration [log]
  local name=$1 outcome=$2 raw=$3 duration=$4
  local log="$OUT/$name.log"
  [ "$#" -lt 5 ] || log=$5
  RECORD_NAME="$name" RECORD_OUTCOME="$outcome" RECORD_RAW="$raw" RECORD_DURATION="$duration" \
    RECORD_ADDED="${STEP_ADDED:-0}" RECORD_REMOVED="${STEP_REMOVED:-0}" \
    RECORD_COMPARISON="${STEP_COMPARISON:-not_applicable}" RECORD_REFERENCE="${STEP_REFERENCE:-}" \
    RECORD_REASON="${STEP_REASON:-}" RECORD_CHECK_STATUS="${STEP_CHECK_STATUS:-}" \
    RECORD_DIFF_STATUS="${STEP_DIFF_STATUS:-}" RECORD_LOG="$log" \
    RECORD_CHECK_LOG="${STEP_CHECK_LOG:-}" RECORD_OUTPUT="${STEP_OUTPUT:-}" RECORD_DETAIL="${STEP_DETAIL:-}" \
    node - "$RESULTS" <<'NODE' || { echo "could not record $name" >&2; FAILED=1; }
const fs = require('fs');
const number = (value) => value === '' ? null : Number(value);
const record = {
  name: process.env.RECORD_NAME,
  outcome: process.env.RECORD_OUTCOME,
  raw_status: number(process.env.RECORD_RAW),
  duration_seconds: number(process.env.RECORD_DURATION),
  diagnostics: { added: number(process.env.RECORD_ADDED), removed: number(process.env.RECORD_REMOVED) },
  comparison: {
    status: process.env.RECORD_COMPARISON,
    reference: process.env.RECORD_REFERENCE || null,
    reason: process.env.RECORD_REASON || null,
  },
  check_status: number(process.env.RECORD_CHECK_STATUS),
  diff_status: number(process.env.RECORD_DIFF_STATUS),
  log: process.env.RECORD_LOG || null,
  check_log: process.env.RECORD_CHECK_LOG || null,
  output: process.env.RECORD_OUTPUT || null,
  detail: process.env.RECORD_DETAIL || null,
};
fs.appendFileSync(process.argv[2], `${JSON.stringify(record)}\n`);
NODE
}

finish() {
  local end expected=0 label=PASS
  end=$(date +%s)
  if [ "$FAILED" -ne 0 ]; then expected=1; label=FAIL
  elif [ "$REVIEW" -ne 0 ]; then expected=2; label='REVIEW REQUIRED'; fi
  if ! node - "$OUT" "$TIER" "$START" "$end" "$expected" "$RESULTS" > "$OUT/summary.log" 2>&1 <<'NODE'
const fs = require('fs');
const [out, tier, start, end, expected, results] = process.argv.slice(2);
const steps = fs.readFileSync(results, 'utf8').split('\n').filter(Boolean).map((line) => JSON.parse(line));
const failed = steps.some((step) => step.outcome === 'FAIL');
const review = steps.some((step) => step.outcome === 'REVIEW REQUIRED');
const result = failed ? 'FAIL' : review ? 'REVIEW REQUIRED' : 'PASS';
const exitCode = failed ? 1 : review ? 2 : 0;
if (exitCode !== Number(expected)) throw new Error(`result/exit disagreement: ${result} vs ${expected}`);
const sum = (key) => steps.reduce((total, step) => total + (step.diagnostics[key] || 0), 0);
const summary = {
  tier,
  result,
  exit_code: exitCode,
  duration_seconds: Number(end) - Number(start),
  timing: tier === 'phase' ? 'wall clock; background suites overlap other steps' : 'wall clock',
  diagnostics: { added: sum('added'), removed: sum('removed') },
  steps,
  logs: { directory: out, summary: `${out}/summary.json`, summary_log: `${out}/summary.log` },
};
fs.writeFileSync(`${out}/summary.json`, `${JSON.stringify(summary, null, 2)}\n`);
NODE
  then
    echo "== $TIER FAIL in $((end - START))s wall (summary write failed; see $OUT/summary.log)" >&2
    exit 1
  fi
  echo "== $TIER $label in $((end - START))s wall (logs: $OUT)"
  echo "== summary: $OUT/summary.json"
  exit "$expected"
}

require_env() {
  local name=$1 value=$2
  if [ -z "$value" ]; then
    echo "$name is required" > "$OUT/runner.log"
    reset_step
    STEP_REASON="$name is required"
    record runner FAIL 1 0 "$OUT/runner.log"
    FAILED=1
    finish
  fi
}

step() { # name command...: runs, logs, prints a summary line
  local name=$1; shift
  local t
  t=$(date +%s)
  reset_step
  "$@" > "$OUT/$name.log" 2>&1
  local rc=$?
  local review=$STEP_REVIEW
  local duration=$(( $(date +%s) - t ))
  local outcome=PASS
  if [ "$rc" -eq 2 ] && [ "$review" -eq 1 ]; then outcome='REVIEW REQUIRED'
  elif [ "$rc" -ne 0 ]; then outcome=FAIL
  elif [ "$review" -ne 0 ]; then outcome=FAIL; STEP_DETAIL='invalid review status'; fi
  local marker="" command=${1:-}
  case "$command" in
    det)
      marker=$(grep -E -m 1 '^thread .* panicked at |^[[:space:]]*(STALE|LOCALITY)([[:space:]]|:|$)|^DIFF .*removed=([1-9][0-9]* added=[0-9]+|0 added=[1-9][0-9]*)|^\[determinism\] [1-9][0-9]* comparison\(s\) differed$' "$OUT/$name.log" || true)
      ;;
    gate)
      marker=$(grep -E -m 1 '^thread .* panicked at |^[[:space:]]*STALE[[:space:]]|^\[[^]]+\] [1-9][0-9]* difference\(s\) from the cold check$|^FAILED: [1-9][0-9]* difference\(s\) from the cold check$' "$OUT/$name.log" || true)
      ;;
  esac
  if [ -n "$marker" ]; then outcome=FAIL; STEP_DETAIL="failure marker: $marker"; fi
  if [ "$outcome" = FAIL ]; then FAILED=1
  elif [ "$outcome" = 'REVIEW REQUIRED' ]; then REVIEW=1; fi
  record "$name" "$outcome" "$rc" "$duration"
  echo "== $name: $outcome in ${duration}s (raw exit $rc)"
  if [ -n "$STEP_CHECK_STATUS" ]; then
    echo "   check exit $STEP_CHECK_STATUS; diff exit ${STEP_DIFF_STATUS:-n/a}; diagnostics +$STEP_ADDED/-$STEP_REMOVED; comparison $STEP_COMPARISON"
  fi
  grep -E "^\[[a-z_:0-9 ]+(\[.*\])?\] (\+|[0-9]+ difference)|DIFF .*removed|STALE|LOCALITY|panicked|FAILED|differences|IDENTICAL|test result|mismatches|^\[mem\]" \
    "$OUT/$name.log" | grep -v "+0 index, +0 diagnostics\|+0 diagnostics" | head -20
}

validate_check_output() { # name raw-status check-log json-output kind
  local name=$1 rc=$2 log=$3 file=$4 kind=${5:-check}
  local validation="$OUT/$name.$kind.validate.log"
  if [ "$rc" -ne 0 ] && [ "$rc" -ne 1 ]; then
    echo "glua_check exited $rc; expected 0 or 1 with complete output (see $log)"
    return 1
  fi
  if [ ! -s "$file" ]; then
    echo "glua_check wrote no complete output (see $log)"
    return 1
  fi
  if grep -Eq '^thread .* panicked at |^glua_check: only [0-9]+ of [0-9]+ file results arrived; a worker task likely panicked$' "$log"; then
    echo "glua_check reported a panic or incomplete file results (see $log)"
    return 1
  fi
  if grep -E '^Error: ' "$log" | grep -vF 'Error: "exit code: 1"' | grep -q .; then
    echo "glua_check reported an operational error (see $log)"
    return 1
  fi
  if [ "$rc" -eq 0 ] && grep -Fq 'Error: "exit code: 1"' "$log"; then
    echo "glua_check reported an error despite exiting zero (see $log)"
    return 1
  fi
  if ! node -e '
    const { inspect } = require(process.argv[1]);
    const result = inspect(process.argv[2]);
    const rc = Number(process.argv[3]);
    if ((rc === 0 && result.errors !== 0) || (rc === 1 && result.errors === 0)) {
      throw new Error(`exit status ${rc} does not match ${result.errors} error diagnostics`);
    }
  ' "$REPO/tools/diagnostics_diff.js" "$file" "$rc" > "$validation" 2>&1; then
    echo "glua_check wrote invalid, incomplete, or status-inconsistent JSON (see $validation and $log)"
    return 1
  fi
  return 0
}

det() { # corpus jobs env...
  local corpus=$1 jobs=$2; shift 2
  env GLUALS_CHECK_CONVERGENCE=1 DET_CODEBASE="$corpus" DET_ANNOTATIONS="$ANN" DET_JOBS="$jobs" "$@" "$REL/determinism$X"
}

corpus() { # name dir: glua_check JSON, diffed against VALIDATE_REF/<name>.json when configured
  local name=$1 dir=$2
  local output="$OUT/$name.json" check_log="$OUT/$name.check.log"
  local reference diff_json diff_err rc drc report counts
  STEP_CHECK_LOG="$check_log"
  STEP_OUTPUT="$output"
  STEP_COMPARISON=unavailable
  STEP_REASON='current diagnostics unavailable'
  rm -f "$output" "$OUT/$name.diff.json" "$OUT/$name.diff.err" "$OUT/$name.corpus.validate.log" || {
    echo "cannot remove stale corpus output for $name"
    return 1
  }
  # Error diagnostics also exit 1, after the complete JSON writer finishes.
  "$REL/glua_check$X" "$dir" -f json --output "$output" --gmod-annotations "$ANN" > "$check_log" 2>&1
  rc=$?
  STEP_CHECK_STATUS=$rc
  validate_check_output "$name" "$rc" "$check_log" "$output" corpus || return 1
  if [ -z "${VALIDATE_REF:-}" ]; then
    STEP_COMPARISON=not_compared
    STEP_REASON='no reference configured'
    echo "no reference configured for $name; not compared; output kept at $output"
    return 0
  fi
  reference="$VALIDATE_REF/$name.json"
  STEP_REFERENCE="$reference"
  if [ ! -f "$reference" ]; then
    STEP_REASON='reference file missing'
    echo "reference missing for $name: $reference"
    return 1
  fi
  diff_json="$OUT/$name.diff.json"
  diff_err="$OUT/$name.diff.err"
  node "$REPO/tools/diagnostics_diff.js" --json "$reference" "$output" > "$diff_json" 2> "$diff_err"
  drc=$?
  STEP_DIFF_STATUS=$drc
  if [ "$drc" -ne 0 ] && [ "$drc" -ne 1 ]; then
    STEP_REASON='diagnostic diff command failed'
    echo "diagnostic diff failed for $name (exit $drc; see $diff_err)"
    cat "$diff_err"
    return 1
  fi
  report=$(node - "$diff_json" "$drc" <<'NODE'
const fs = require('fs');
const [file, rawStatus] = process.argv.slice(2);
const status = Number(rawStatus);
let result;
try {
  result = JSON.parse(fs.readFileSync(file, 'utf8'));
} catch (error) {
  console.error(`invalid diagnostic diff JSON: ${error.message}`);
  process.exit(1);
}
const countsValid = result && ['added', 'removed', 'differences'].every((key) =>
  Number.isInteger(result[key]) && result[key] >= 0);
const statusValid = result && ((status === 0 && result.status === 'identical' && result.differences === 0)
  || (status === 1 && result.status === 'different' && result.differences > 0));
const linesValid = result && Array.isArray(result.lines)
  && result.lines.length <= result.differences && result.lines.every((line) => typeof line === 'string');
if (!countsValid || !statusValid || !linesValid || result.differences !== result.added + result.removed) {
  console.error('invalid diagnostic diff result');
  process.exit(1);
}
console.log(`${result.added} ${result.removed} ${result.differences}`);
console.log(result.status === 'identical' ? 'IDENTICAL' : `${result.differences} differences`);
for (const line of result.lines) console.log(line.slice(0, 300));
NODE
  ) || {
    STEP_REASON='invalid diagnostic diff result'
    echo "diagnostic diff returned invalid data for $name (see $diff_json and $diff_err)"
    cat "$diff_err"
    return 1
  }
  counts=${report%%$'\n'*}
  read -r STEP_ADDED STEP_REMOVED STEP_DIFFERENCES <<< "$counts"
  printf '%s\n' "${report#*$'\n'}"
  STEP_COMPARISON=compared
  STEP_REASON=""
  if [ "$STEP_DIFFERENCES" -gt 0 ]; then
    STEP_REVIEW=1
    return 2
  fi
  return 0
}

mode_check() { # cache|query name dir: tool-reported mismatches must be 0
  local mode=$1 name=$2 dir=$3 setting
  case "$mode" in
    cache) setting=GLUALS_CHECK_CACHE=1 ;;
    query) setting=GLUALS_CHECK_QUERY=1 ;;
    *) echo "unknown checker mode: $mode"; return 1 ;;
  esac
  local output="$OUT/$name.$mode.json" log="$OUT/$name.$mode.txt"
  STEP_CHECK_LOG="$log"
  STEP_OUTPUT="$output"
  rm -f "$output" "$OUT/$name.$mode.validate.log" || {
    echo "cannot remove stale $mode output for $name"
    return 1
  }
  env "$setting" timeout 1800 "$REL/glua_check$X" "$dir" -f json --output "$output" --gmod-annotations "$ANN" > "$log" 2>&1
  local rc=$?
  STEP_CHECK_STATUS=$rc
  validate_check_output "$name" "$rc" "$log" "$output" "$mode" || return 1
  local n
  n=$(grep -cE "^\[$mode\] .*mismatch(:|[[:space:]]|$)" "$log" || true)
  case "$n" in ''|*[!0-9]*) echo "could not count $mode mismatches"; return 1 ;; esac
  echo "$n mismatches"
  if [ "$n" -ne 0 ]; then STEP_DETAIL="$n $mode mismatches"; return 1; fi
  return 0
}

gate() { # dir file find replace reference: the corpus step's glua_check of the same build
  LSP_SERVER="$REL/glua_ls$X" GLUA_CHECK="$REL/glua_check$X" LSP_CODEBASE="$1" LSP_ANNOTATIONS="$ANN" node tools/lsp_drift.js --file "$2" \
    --edit-find "$3" --edit-replace "$4" --reference "$5"
}

# Target edits: path<TAB>find<TAB>replace, \n escaped.
VB_FILE=lua/glide/sh_lighting_api.lua
VB_FIND='function Lighting.GetAdapter(name)'
VB_REPLACE='function Lighting.GetAdapter(name, extra)'
printf '%s\t%s\t%s\n' "$VB_FILE" "$VB_FIND" "$VB_REPLACE" > "$OUT/vb.edits"
CR_FILE=gamemode/core/sh_data.lua
CR_FIND='function cityrp.data.Set(key, value, bGlobal, bIgnoreMap)'
CR_REPLACE='function cityrp.data.Set(key, value, bGlobal, bIgnoreMap, extra)'
{ printf '%s\t%s\t%s\n' "$CR_FILE" "$CR_FIND" "$CR_REPLACE"
  printf '%s\t%s\t%s\n' gamemode/core/sh_configuration.lua 'cityrp.configuration["Quick AutoRefresh"] = false' \
    'if SERVER then cityrp.realmProbe = 1 end\n\ncityrp.configuration["Quick AutoRefresh"] = false'
} > "$OUT/cityrp.edits"
CR_CORE=gamemode/core/sh_data.lua,gamemode/core/sh_configuration.lua,gamemode/core/sh_util.lua

require_env GLUALS_ANNOTATIONS "$ANN"
if [ "$TIER" = change ] || [ "$TIER" = phase ]; then
  require_env GLUALS_VB "${GLUALS_VB:-}"
  VB=$GLUALS_VB
fi
if [ "$TIER" = step ] || [ "$TIER" = phase ]; then
  require_env GLUALS_CITYRP "${GLUALS_CITYRP:-}"
  CR=$GLUALS_CITYRP
fi
if [ "$TIER" = phase ]; then
  require_env GLUALS_GAMEMODES "${GLUALS_GAMEMODES:-}"
  GM=$GLUALS_GAMEMODES
fi

if [ -z "${SKIP_BUILD:-}" ] && [ -z "${VALIDATE_BIN:-}" ]; then
  echo "== build"
  BUILD_START=$(date +%s)
  cargo build --release -p determinism -p glua_check -p glua_ls > "$OUT/build.log" 2>&1
  BUILD_RC=$?
  BUILD_DURATION=$(( $(date +%s) - BUILD_START ))
  grep -E "^error|Finished" "$OUT/build.log" || true
  BUILD_OUTCOME=PASS
  if [ "$BUILD_RC" -ne 0 ] || grep -Eq '^thread .* panicked at |^error(\[|:)' "$OUT/build.log"; then
    BUILD_OUTCOME=FAIL
    FAILED=1
  fi
  reset_step
  record build "$BUILD_OUTCOME" "$BUILD_RC" "$BUILD_DURATION"
  echo "== build: $BUILD_OUTCOME in ${BUILD_DURATION}s (raw exit $BUILD_RC)"
  [ "$BUILD_OUTCOME" = PASS ] || finish
else
  reset_step
  if [ -n "${VALIDATE_BIN:-}" ] && [ -n "${SKIP_BUILD:-}" ]; then
    STEP_DETAIL='VALIDATE_BIN and SKIP_BUILD are set'
  elif [ -n "${VALIDATE_BIN:-}" ]; then
    STEP_DETAIL='VALIDATE_BIN is set; using prebuilt binaries'
  else
    STEP_DETAIL='SKIP_BUILD is set'
  fi
  record build SKIPPED "" 0 ""
  echo "== build: SKIPPED ($STEP_DETAIL)"
fi

TARGET_STAGES=schedule,schedule:deferred,edit,revert,noop,reload,delete,recreate,gate

step drift_suite node --test tools/lsp_drift.test.js

if [ "$TIER" = change ] || [ "$TIER" = phase ]; then
  if [ "$TIER" = phase ]; then
    # The fingerprint check runs the whole suite; it overlaps the harness runs,
    # which leave most cores idle.
    rm -f "$OUT/suite_fingerprints.status" "$OUT/suite_fingerprints.duration" \
      "$OUT/suite_ls.status" "$OUT/suite_ls.duration" || {
      echo "cannot clear stale background suite status" >&2
      exit 1
    }
    SUITES_START=$(date +%s)
    ( rc=0
      suite_t=$(date +%s)
      GLUALS_CHECK_FINGERPRINTS=1 cargo test -p glua_code_analysis --lib > "$OUT/suite_fingerprints.log" 2>&1
      suite_rc=$?
      printf '%s\n' "$suite_rc" > "$OUT/suite_fingerprints.status"
      printf '%s\n' "$(( $(date +%s) - suite_t ))" > "$OUT/suite_fingerprints.duration"
      [ "$suite_rc" -eq 0 ] || rc=1
      suite_t=$(date +%s)
      cargo test -p glua_ls > "$OUT/suite_ls.log" 2>&1
      suite_rc=$?
      printf '%s\n' "$suite_rc" > "$OUT/suite_ls.status"
      printf '%s\n' "$(( $(date +%s) - suite_t ))" > "$OUT/suite_ls.duration"
      [ "$suite_rc" -eq 0 ] || rc=1
      exit "$rc" ) &
    SUITES=$!
  else
    step suite cargo test -p glua_code_analysis --lib
  fi
  step vb_corpus corpus vb "$VB"
  step vb_det det "$VB" 4 DET_EDITS="$OUT/vb.edits" DET_ONLY="$VB_FILE" DET_STAGES=split:2,shift,$TARGET_STAGES
  step vb_gate gate "$VB" "$VB_FILE" "$VB_FIND" "$VB_REPLACE" "$OUT/vb.json"
  [ -n "${CHECK_CACHE:-}" ] && step vb_cache mode_check cache vb "$VB"
  [ -n "${CHECK_QUERY:-}" ] && step vb_query mode_check query vb "$VB"
fi

if [ "$TIER" = step ]; then
  step cityrp_corpus corpus cityrp "$CR"
  step cityrp_det det "$CR" 2 DET_EDITS="$OUT/cityrp.edits" DET_ONLY="$CR_FILE" DET_STAGES=$TARGET_STAGES
  step cityrp_gate gate "$CR" "$CR_FILE" "$CR_FIND" "$CR_REPLACE" "$OUT/cityrp.json"
  [ -n "${CHECK_CACHE:-}" ] && step cityrp_cache mode_check cache cityrp "$CR"
  [ -n "${CHECK_QUERY:-}" ] && step cityrp_query mode_check query cityrp "$CR"
fi

if [ "$TIER" = phase ]; then
  step vb_hubs det "$VB" 4 DET_HUBS=6 DET_EACH=1 DET_STAGES=touch,shift,delete,recreate,rename
  step vb_stride det "$VB" 4 DET_STRIDE=10 DET_STAGES=touch,shift
  for g in "$GM"/*/; do
    step "gm_$(basename "$g")" det "$g" 4 DET_STAGES=schedule,schedule:deferred
  done
  # Helix's item registry and config: loops of statements across its item files.
  [ -d "$GM/helix" ] && step gm_helix_sweep det "$GM/helix" 4 DET_HUBS=4 DET_EACH=1 \
    DET_ONLY=gamemode/core/libs/sh_item.lua,gamemode/core/meta/sh_item.lua,gamemode/core/sh_config.lua \
    DET_STAGES=touch,shift,delete,recreate,rename
  # Typed into while cleared loops settle, with other files put ahead between slices.
  [ -d "$GM/helix" ] && step gm_helix_typing det "$GM/helix" 4 DET_TARGETS=gamemode/core/libs/sh_item.lua \
    DET_EDIT_FIND='function ix.item.Get(identifier)' DET_EDIT_REPLACE='function ix.item.Get(identifier, extra)' \
    DET_STAGES=typing,gate
  step cityrp_corpus corpus cityrp "$CR"
  step cityrp_det det "$CR" 2 DET_EDITS="$OUT/cityrp.edits" DET_HUBS=5 DET_ONLY="$CR_CORE" \
    DET_STAGES=$TARGET_STAGES,shift,rename
  step cityrp_gate gate "$CR" "$CR_FILE" "$CR_FIND" "$CR_REPLACE" "$OUT/cityrp.json"
  [ -n "${CHECK_CACHE:-}" ] && step cityrp_cache mode_check cache cityrp "$CR"
  [ -n "${CHECK_QUERY:-}" ] && step cityrp_query mode_check query cityrp "$CR"
  wait "$SUITES"
  SUITES_RC=$?
  SUITES_DURATION=$(( $(date +%s) - SUITES_START ))
  SUITES_OUTCOME=PASS
  SUITES_MARKER=$(grep -Eih -m 1 '^thread .* panicked at |^test result: FAILED' \
    "$OUT/suite_fingerprints.log" "$OUT/suite_ls.log" 2>/dev/null || true)
  if [ "$SUITES_RC" -ne 0 ] || [ -n "$SUITES_MARKER" ]; then SUITES_OUTCOME=FAIL; FAILED=1; fi
  reset_step
  STEP_DETAIL='combined background wall; overlaps other steps'
  [ -z "$SUITES_MARKER" ] || STEP_DETAIL="$STEP_DETAIL; failure marker: $SUITES_MARKER"
  record suites "$SUITES_OUTCOME" "$SUITES_RC" "$SUITES_DURATION" "$OUT/suite_fingerprints.log"
  echo "== suites: $SUITES_OUTCOME in ${SUITES_DURATION}s combined wall (overlaps other steps; raw exit $SUITES_RC)"
  for suite in suite_fingerprints suite_ls; do
    reset_step
    suite_outcome=PASS
    suite_raw=""
    suite_duration=$SUITES_DURATION
    if [ ! -f "$OUT/$suite.status" ] || [ ! -f "$OUT/$suite.duration" ]; then
      suite_outcome=FAIL
      STEP_REASON='background suite status unavailable'
    else
      suite_raw=$(cat "$OUT/$suite.status")
      suite_duration=$(cat "$OUT/$suite.duration")
      case "$suite_raw" in ''|*[!0-9]*) suite_outcome=FAIL; STEP_REASON='invalid background suite status' ;; esac
      case "$suite_duration" in ''|*[!0-9]*) suite_outcome=FAIL; STEP_REASON='invalid background suite duration' ;; esac
    fi
    if [ "$suite_outcome" = PASS ] && [ "$suite_raw" -ne 0 ]; then suite_outcome=FAIL; fi
    if [ "$suite_outcome" = PASS ] && grep -Eq '^thread .* panicked at |^test result: FAILED' "$OUT/$suite.log"; then
      suite_outcome=FAIL
      STEP_DETAIL='failure marker in background log'
    fi
    if [ "$suite_outcome" = FAIL ]; then FAILED=1; fi
    record "$suite" "$suite_outcome" "$suite_raw" "$suite_duration" "$OUT/$suite.log"
    if [ "$suite_outcome" = PASS ]; then
      echo "== $suite: PASS in ${suite_duration}s (raw exit $suite_raw)"
    else
      echo "== $suite: FAIL (raw exit ${suite_raw:-unavailable}; see $OUT/$suite.log)"
    fi
  done
  echo "== suites:"; grep -hE "test result|FAILED|panicked" "$OUT/suite_fingerprints.log" "$OUT/suite_ls.log" | head || true
fi

finish
