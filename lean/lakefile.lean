import Lake
open Lake DSL

package booleanIntervals where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib BooleanIntervals where
  srcDir := "."
  roots := #[`BooleanIntervals]

lean_exe auditAxioms where
  srcDir := "."
  root := `AuditAxioms
