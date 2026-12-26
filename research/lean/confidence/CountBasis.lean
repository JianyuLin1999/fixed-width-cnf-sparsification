import CountPotential
import CountProject

/-!
# A single cover leaves an independent residual set
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact.Edit

theorem edit_single (hw : ∀ v, 0 < w v) (ho : ∀ i, Pure H W w T (f i)) (i : I) :
    0 ≤ editPrice H W w f T {i} := by
  have he : core W f {i} = f i := by
    ext v
    simp only [mem_core,mem_singleton,forall_eq]
    exact and_iff_right_of_imp fun h => (ho i).1 h
  have hn : ∀ u ∈ W \ f i, ∀ v ∈ W \ f i, ({u,v} : Finset V) ∉ H := by
    intro u hu v hv h
    obtain ⟨l,hl,hf⟩ := touches.mp (ho i).2.2 _ h
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact (mem_sdiff.mp hu).2 hf
    exact (mem_sdiff.mp hv).2 hf
  have ha : Free H (W \ f i) := fun v hv => by simpa using hn v hv v hv
  have hb := (Layout.clear _ ha).bound hw
  rw [links_vanish w hn] at hb
  unfold editPrice left mass
  rw [he,(ho i).2.1]
  linarith only [hb]

theorem edit_whole (hw : ∀ v, 0 < w v) (H : Graph V) (J : Finset I) :
    editPrice H W w f T J ≤ T - rho H w W / 72 := by
  have ha : core W f J ⊆ W := filter_subset _ _
  have he := rho_erase hw H ha
  unfold editPrice left mass
  unfold vol at he
  linarith only [he,show 0 ≤ ∑ v ∈ core W f J, w v from sum_nonneg fun v _ => (hw v).le]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
