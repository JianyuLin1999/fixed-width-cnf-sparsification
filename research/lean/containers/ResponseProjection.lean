import ResponseHarris

/-!
# Passing reductions through a single independent child
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {ι : Type*} {L : ι → Finset V} {D : Finset ι} {σ : Finset ι → Prop}
  {Q : ι → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {α : Type*} {f g : Finset V → ℝ} {A : Finset V → α}

structure Channel (U : Finset V) (P B : Finset V → Prop) : Prop where
  witness : ∃ (T : Finset V), ∃ g h : Finset V → ℝ,
    Disjoint T U ∧ Only T g ∧ Only T h ∧
    (∀ X, 0 ≤ h X) ∧ ∀ X, testFn B X = g X + h X * testFn P X

theorem Channel.preserve {B : Finset V → Prop} (hc : Channel U P B)
    (ha : 0 ≤ a) (hp : Off U P)
    (hf : Only U f) (hg : Only U g)
    (h : saving W a P g ≤ saving W a P f) :
    saving W a B g ≤ saving W a B f := by
  obtain ⟨T,l,m,ht,hl,hm,h₀,hb⟩ := hc.witness
  have h₁ : Only U (testFn P) := by
    intro v hv X
    simp only [testFn,hp v hv]
  have hp' : testFn B = fun X => l X + m X * testFn P X := funext hb
  have hh (u : Finset V → ℝ) (hu : Only U u) :
      saving W a B u = law W a m * saving W a P u := by
    have h₂ : Only U (fun X => testFn P X * u X) := by
      intro v hv X
      simp only [h₁ v hv,hu v hv]
    simp only [saving,accept,hp',add_mul,mul_assoc,law_add']
    rw [separate ht hm h₁,separate ht hl hu,separate ht hm h₂]
    ring
  have hn : 0 ≤ law W a m := by
    simpa only [law_const] using law_mono ha (W:=W) (f:=fun _ => 0) (g:=m) (fun X _ => h₀ X)
  rw [hh g hg,hh f hf]
  exact mul_le_mul_of_nonneg_left h hn

def blockPrice (P : Finset V → Prop) (w : ℝ) (X : Finset V) : ℝ :=
  if P X then 0 else w

theorem blockPrice.only (hp : Off U P) (w : ℝ) : Only U (blockPrice P w) := by
  intro v hv X
  simp only [blockPrice,hp v hv]

omit [DecidableEq V] in
theorem blockPrice.save (P : Finset V → Prop) (w a : ℝ) (W : Finset V) :
    saving W a P (blockPrice P w) = accept W a P * law W a (blockPrice P w) := by
  have h : (fun X => testFn P X * blockPrice P w X) = fun _ => 0 := by
    funext X
    by_cases he : P X <;> simp [testFn,blockPrice,he]
  rw [saving,h,law_const,sub_zero]


end
end Flagship.Containers.Routing
