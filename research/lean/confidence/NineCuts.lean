import NineCommon

/-!
# An upper bound on the intersection of distinct profiles
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
theorem charge_common (h : Q ⊆ P) (i : Fin 9) :
    charge f P i ⊆ common f Q := by
  intro v hv
  obtain ⟨⟨ha,hd⟩,_⟩ := (show (v ∈ active f ∧ Disjoint P (row f v)) ∧ i ∈ row f v by
    simpa only [charge,common,mem_filter] using hv)
  exact mem_filter.mpr ⟨ha,hd.mono_left h⟩

theorem System.pair (h : System H W w T f) (ha : Occurs f P) (hb : Occurs f Q)
    (hn : P ≠ Q) : (P ∩ Q).card ≤ 2 := by
  by_contra! hi
  have hp := card_pos.mp (by omega : 0 < (P ∩ Q).card)
  have hl := h.bound hp
  have he : 2 ≤ level (P ∩ Q).card := by unfold level;split_ifs <;> omega
  have h₂ : (2:ℝ) ≤ level (P ∩ Q).card := by exact_mod_cast he
  suffices hs : 2 ≤ mass w (common f (P ∩ Q)) by linarith [h.small]
  have aux (A B : Set9) (ha : Occurs f A) (hb : Occurs f B)
      (hp : (A ∩ B).Nonempty) (hn : ¬ B ⊆ A) : 2 ≤ mass w (common f (A ∩ B)) := by
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
    obtain ⟨v,hv,he⟩ := hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    have hj' : j ∉ B := by rw [←he]; simpa using hj
    have h₁ := h.unit ha (hp.mono inter_subset_left) hi'
    have h₂ := h.unit ⟨v,hv,he⟩ (hp.mono inter_subset_right) hj'
    have hd : Disjoint (charge f A i) (charge f B j) :=
      disjoint_left.mpr fun _ hu hv => disjoint_left.mp
        (mem_filter.mp (mem_filter.mp hv).1).2 hi (mem_filter.mp hu).2
    have hh := disjoint_charge h.pos hd (charge_common (f:=f) (P:=A) inter_subset_left i)
      (charge_common (f:=f) (P:=B) inter_subset_right j)
    unfold mass at *
    linarith
  by_cases hba : Q ⊆ P
  · rw [inter_comm]
    exact aux _ _ hb ha (by rwa [inter_comm]) (fun i => hn (Subset.antisymm i hba))
  exact aux _ _ ha hb hp hba

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
