import TranscriptMoves

/-!
# A finite small family witnessing every low-conflict pair of sets
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {L R : Type} [Fintype L] [Fintype R] {G : Matrix L R}
  {θ z ρ : ℝ}

def Fat (ρ : ℝ) : Record L R → Prop
  | .inl D => ¬thin ρ D
  | .inr D => ¬thin ρ D

theorem volume_pos (l q : ℕ) : 1 ≤ Typical.volume l q := by
  have h := single_le_sum (f:=fun i => l.choose i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ range (q+1) by simp)
  simpa only [Typical.volume,Nat.choose_zero_right] using h

theorem tree {U : Finset L} {V : Finset R} {l q : ℕ} (hg : Wide G ρ z) (hθ : 0 ≤ θ) (hz : 0 < z)
    (hl : U.card + l = Fintype.card L)
    (hq : size R < V.card + ((q:ℝ)+1)*z) :
    ∃ D : Finset (Record L R), D.card ≤ Typical.volume l q ∧
      (∀ s ∈ D, Fat ρ s) ∧ ∀ A Z, ∃ s ∈ D, Pays G θ z U V q A Z s := by
  by_cases hu : thin ρ U
  case neg =>
    refine ⟨{.inl U},by rw [card_singleton]; exact volume_pos _ _,?_,?_⟩
    · simpa [Fat]
    intro A Z
    refine ⟨_,mem_singleton_self _,?_⟩
    rw [Pays]
    linarith only [loss_nn G A U Z,mul_nonneg (mul_nonneg hθ hz.le) (Nat.cast_nonneg (α:=ℝ) q)]
  by_cases hv : thin ρ V
  case neg =>
    refine ⟨{.inr V},by rw [card_singleton]; exact volume_pos _ _,?_,?_⟩
    · simpa [Fat]
    intro A Z
    refine ⟨_,mem_singleton_self _,?_⟩
    exact le_add_of_nonneg_right (mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ V))))
  obtain ⟨a,ha,h⟩ := hg U V hu hv
  have h₁ := card_le_univ (insert a U)
  rw [card_insert_of_notMem ha] at h₁
  have h₂ : (insert a U).card+(l-1) = Fintype.card L := by rw [card_insert_of_notMem ha]; omega
  have hl' : l-1 < l := by omega
  obtain ⟨D₀,h₀,hf₀,ht₀⟩ := tree hg hθ hz h₂ hq
  obtain ⟨hq',hh⟩ := room_for_take hq h
  obtain ⟨D₁,h₁',hf₁,ht₁⟩ := tree hg hθ hz h₂ hh
  refine ⟨D₀ ∪ D₁,?_,?_,?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add h₀ h₁').trans ?_)
    have ht := volume_step (l-1) (q-1)
    rw [Nat.sub_add_cancel hq',Nat.sub_add_cancel (by omega : 1 ≤ l)] at ht
    exact ht.symm.le
  · intro s hs
    exact (mem_union.mp hs).elim (hf₀ _) (hf₁ _)
  intro A Z
  by_cases hs : takeRow G θ A Z V a
  · obtain ⟨s,hs',ht⟩ := ht₁ A Z
    have ht' := take ha hs ht
    rw [Nat.sub_add_cancel hq'] at ht'
    exact ⟨_,mem_union_right _ hs',ht'⟩
  obtain ⟨s,hs',ht⟩ := ht₀ A Z
  exact ⟨_,mem_union_left _ hs',skip ha h hθ hs ht⟩
termination_by l
decreasing_by all_goals omega

end
end Robust
