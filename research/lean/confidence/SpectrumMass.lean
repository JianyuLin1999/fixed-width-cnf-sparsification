import SpectrumFree

/-!
# Basic bounds on the masses of intersections
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

omit [DecidableEq V] in
theorem mass_nn (hw : ∀ v, 0 < w v) (S : Finset V) : 0 ≤ mass w S :=
  sum_nonneg fun v _ => (hw v).le

omit [DecidableEq V] in
theorem mass_mono (hw : ∀ v, 0 < w v) (hs : S ⊆ B) : mass w S ≤ mass w B :=
  sum_le_sum_of_subset_of_nonneg hs fun v _ _ => (hw v).le

theorem mass_union (hw : ∀ v, 0 < w v) (S B : Finset V) :
    mass w (S ∪ B) ≤ mass w S + mass w B := by
  unfold mass
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (mass_nn hw _)

theorem mass_add (h : Disjoint S B) (w : V → ℝ) :
    mass w (S ∪ B) = mass w S + mass w B := sum_union h

theorem mass_split (S B : Finset V) (w : V → ℝ) :
    mass w (S \ B) + mass w (S ∩ B) = mass w S := split_sum _ _ _

theorem common_bound (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hne : B ≠ D) :
    mass w (B ∩ D) ≤ T-1 := by
  unfold mass
  linarith [hb.distance hd hc hw hne,split_sum B D w,hb.2.1]

theorem two_miss (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hbd : B ≠ D) (hbf : B ≠ F) (ht : T < 2) :
    ∃ v ∈ B, v ∉ D ∧ v ∉ F := by
  by_contra! h
  have hs : B ⊆ B ∩ D ∪ B ∩ F := by
    intro v hv
    specialize h v hv
    simp only [mem_union,mem_inter,hv,true_and]
    tauto
  have hh : mass w B = T := hb.2.1
  linarith [mass_mono hw hs,mass_union hw (B ∩ D) (B ∩ F),
    common_bound hw hc hb hd hbd,common_bound hw hc hb hf hbf]

end
end Flagship.Containers.Routing.Precision.Spectrum
