
#[cfg(test)]
mod test {
    use crate::{DiagnosticCode, LuaType, VirtualWorkspace};

    #[test]
    fn test_definition_modifier_on_union() {
        let mut ws = VirtualWorkspace::new();
        ws.def(
            r#"
                ---@class MyDefClass
                ---@field name string

                ---@return (definition) MyDefClass?
                local function GetDef() return MyDefClass end

                local Def = GetDef()
            "#,
        );
        let ty = ws.expr_ty("Def");
        // The (definition) modifier must yield Def, not Ref: with Def the member is a class/static field other instances see; with Ref it is an instance field.

        ws.def(
             r#"
                ---@class MyDefClass2
                ---@field name string

                ---@return (definition) MyDefClass2?
                local function GetDef() return MyDefClass2 end

                local Def = GetDef()
                Def.newMethod = function() end -- Should add to class
            "#,
        );

        ws.def(
            r#"
                local inst = {} ---@type MyDefClass2
                local _ = inst.newMethod -- Should be defined if Def worked
            "#
        );
    }
}
