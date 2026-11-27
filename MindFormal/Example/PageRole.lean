import MindFormal.Example.PageRoleRead
import MindFormal.Example.PageRoleRouting
set_option linter.style.header false

/-! PG1.13's eleven-content member of the existing admitted page family. -/
namespace MindFormal.PageRole
noncomputable section
open PageFamily
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Names are f,t,o,L,R,A1,B1,A2,B2,p,q in that order. A permutation
renames the contents, including every allowed old/novel atom relabeling. -/
def parameters (π : Equiv.Perm (Fin 11)) : Parameters 11 where
  activity := ⟨100000000,1,1/100000000000,by norm_num,by norm_num,by norm_num,by norm_num⟩
  a := 1/10000000000000000
  m := 1/100000000
  s := 1/100000000000000000
  rate := 10
  β := 1/100
  awareness := 5/100000000000
  attention := 1/10
  action := 1/10000000000
  pause := fun _ ↦ 1/100
  outputs := fun i ↦ decide (i = π 3 ∨ i = π 4)
  saturated := false
  κ := PageDelivery.roleDelivery
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := by norm_num
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := PageDelivery.roleDelivery_nonnegative

def acquisitionEnd : ℝ≥0 := 19 / 5
def blankStart : ℝ≥0 := 37 / 10
def queryLength : ℝ≥0 := 1 / 10000
def allEnd : ℝ≥0 := acquisitionEnd+(queryLength+queryLength)
def relationCap : ℝ := 1/10000000
def queryCap : ℝ := 2/10000000
def noiseLevel : ℝ := 1/100000000000000
def demoTarget : ℝ := 1/4-1/100000000000

/-- The printed conservative variation 20 is retained in every numeric bill. -/
def acquisitionError (π : Equiv.Perm (Fin 11)) : ℝ :=
  roleLinkError (parameters π) 1 1 relationCap 20 noiseLevel noiseLevel acquisitionEnd

def queryChange (π : Equiv.Perm (Fin 11)) : ℝ :=
  roleQueryChange (parameters π) 1 queryCap queryLength (2*noiseLevel)

def demoDose (π : Equiv.Perm (Fin 11)) : ℝ :=
  roleDemoLower (parameters π) 2 1 demoTarget 1

def queryError (π : Equiv.Perm (Fin 11)) : ℝ := acquisitionError π+queryChange π

end
end MindFormal.PageRole
