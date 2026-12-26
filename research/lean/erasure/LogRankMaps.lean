import LogRankAll

/-!
# The logarithmic fingerprint bound for every rank
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

/-- One common container and the empty fingerprint suffice at rank at most one. -/
theorem singleton_maps (hr : ∀ E ∈ H, E.card ≤ 1) (hq : 0 ≤ q) (hd : 0 ≤ δ)
    (W : Finset V) : Maps H W q δ 0 := by
  let C := W.filter fun i => {i} ∉ H
  refine ⟨fun _ => ∅,fun _ => C,fun X hx hh => ⟨empty_subset _,?_,filter_subset _ _,?_,?_⟩⟩
  · intro i hi
    exact mem_filter.mpr ⟨hx hi,fun he => hh _ he (singleton_subset_iff.mpr hi)⟩
  · simp
  · have he : induced H C = ∅ := by
      apply eq_empty_of_forall_notMem
      intro E he
      obtain ⟨hm,hc⟩ := mem_filter.mp he
      rcases E.eq_empty_or_nonempty with hu|⟨i,hi⟩
      · subst E
        exact hh _ hm (empty_subset _)
      have hv : {i} = E := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
        (by simpa using hr E hm)
      exact (mem_filter.mp (hc hi)).2 (hv.symm ▸ hm)
    change Costs q δ (induced H C) C
    rw [he]
    refine ⟨∅,by simp [Covers],?_⟩
    simp only [Fragments.price,sum_empty]
    positivity

variable [Fintype V]

theorem five_two (hh : ∀ E ∈ H, E.card ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ < 1/2) (W : Finset V) :
    Maps H W q δ ((4*2^(60:ℕ))*log r) := by
  rcases lt_or_ge r 2 with hr|hr
  · rw [low_rank_log hr,mul_zero]
    exact singleton_maps (fun E he => (hh E he).trans (by omega)) hq.le hd.le W
  exact conjecture_five_two hr hh hq hd hd' W

end
end Flagship.Containers.Routing.Erasure
