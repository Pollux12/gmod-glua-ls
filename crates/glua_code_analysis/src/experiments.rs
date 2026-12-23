//! Switches for performance experiments, each read once from the environment.
//! Tests run with every switch on.

macro_rules! switches {
    ($($name:ident = $variable:literal;)*) => {
        $(pub(crate) fn $name() -> bool {
            static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            *ENABLED.get_or_init(|| cfg!(test) || std::env::var_os($variable).is_some())
        })*
    };
}

switches! {
    shared_flow_visits = "EXP_FLOW_VISITS";
    flow_skip = "EXP_FLOW_SKIP";
    flow_calls = "EXP_FLOW_CALLS";
    absent_var_refs = "EXP_ABSENT_VAR_REFS";
    condition_paths = "EXP_CONDITION_PATHS";
    branch_paths = "EXP_BRANCH_PATHS";
    dynamic_field_sites = "EXP_DYNAMIC_SITES";
    global_types = "EXP_GLOBAL_TYPES";
    merged_members = "EXP_MERGED_MEMBERS";
}
