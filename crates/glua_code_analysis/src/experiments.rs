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
}
