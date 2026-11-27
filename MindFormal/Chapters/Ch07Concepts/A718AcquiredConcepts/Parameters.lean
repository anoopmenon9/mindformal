/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.AstraCarried.Primitives

/-! Primitive parameters for the two existential CT1 witnesses. -/

namespace MindFormal.A718AcquiredConcepts

def witnessParameters : AstraCarried.Parameters where
  ν := 1
  m := 1
  rate := 1
  ν_pos := by norm_num
  m_pos := by norm_num
  rate_pos := by norm_num
  awareness := 0
  awareness_nonneg := le_rfl

end MindFormal.A718AcquiredConcepts
