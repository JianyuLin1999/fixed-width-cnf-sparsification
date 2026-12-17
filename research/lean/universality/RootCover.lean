import RootReverse

/-!
# Enveloping any exceptional set by separated patches
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

theorem ReadyPatches.envelope (hr : ReadyPatches H X Δ K L D M ω p)
    (hq : Set.PairwiseDisjoint (𝒯 : Set (Finset (Fin n))) id) (hg : ∀ T ∈ 𝒯, against T K L M c ω p G)
    (ht : ∀ T ∈ 𝒯, spacious T X K c)
    (hy : Y.card + U.card*K ≤ X.card * K) (hu : U ⊆ X) (hl : (U.card:ℝ) < ω^𝒯.card) :
    ∃ B : Finset (Patch n), Envelop H G X Y U (𝒯.biUnion id) K D ω p B := by
  induction 𝒯 using Finset.induction_on generalizing Y U with
  | empty =>
    rw [card_empty,pow_zero] at hl
    have he : U = ∅ := card_eq_zero.mp (by
      have ht : U.card < 1 := by exact_mod_cast hl
      omega)
    subst U
    exact ⟨∅,Roster.empty ..,by simp,by simp,by simp⟩
  | @insert T Q h ih =>
    have h₀ : Q ⊆ insert T Q := subset_insert ..
    obtain ⟨B,hb,hs⟩ := hr.round (hg T (mem_insert_self ..)) hy hu (ht T (mem_insert_self ..))
    have h₁ : Disjoint T (Q.biUnion id) := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨T',ht',he⟩ := mem_biUnion.mp hv'
      exact disjoint_left.mp (hq (mem_insert_self ..) (h₀ ht') (fun h' => h (h'.symm ▸ ht'))) hv he
    have h₂ : (Y ∪ B.biUnion Patch.zone).card + (U \ B.image Patch.root).card*K ≤ X.card*K := by
      have h₃ := card_sdiff_add_card_eq_card hb.roots
      rw [hb.roster.roots] at h₃
      have h₄ := (card_union_le Y (B.biUnion Patch.zone)).trans
        (Nat.add_le_add_left hb.roster.zones _)
      refine (Nat.add_le_add_right h₄ _).trans ?_
      rw [Nat.add_assoc,←Nat.add_mul,Nat.add_comm B.card,h₃]
      exact hy
    have h₅ : ((U \ B.image Patch.root).card:ℝ) < ω^Q.card := by
      rw [card_insert_of_notMem h,pow_succ] at hl
      exact lt_of_mul_lt_mul_right (hs.trans_lt hl) (by linarith [hr.rise])
    obtain ⟨B',he⟩ := ih (Set.PairwiseDisjoint.subset hq h₀)
      (fun T' h' => hg _ (h₀ h')) (fun T' h' => ht _ (h₀ h')) h₂ (sdiff_subset.trans hu) h₅
    rw [biUnion_insert]
    exact hb.combine he h₁

theorem ReadyPatches.cover (hr : ReadyPatches H X Δ K L D M ω p)
    (hq : Set.PairwiseDisjoint (𝒯 : Set (Finset (Fin n))) id) (hg : ∀ T ∈ 𝒯, against T K L M c ω p G)
    (ht : ∀ T ∈ 𝒯, spacious T X K c) (hl : 𝒯.card = L) :
    ∃ B : Finset (Patch n), Roster H G X ∅ K D ω p B ∧ B.card ≤ X.card ∧
      X ⊆ B.biUnion Patch.site := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr.large)
  have hh : (X.card:ℝ) < (n:ℝ) := by
    have hg := hr.sparse
    by_contra! h
    exact (not_lt_of_ge hg) ((lt_mul_of_one_lt_right hn hr.rise).trans_le
      (mul_le_mul_of_nonneg_right h (by linarith [hr.rise])))
  obtain ⟨B,hb⟩ := hr.envelope hq hg ht (Y:=∅) (U:=X) (by simp) Subset.rfl
    (by rw [hl];exact hh.trans_le hr.rounds)
  exact ⟨B,hb.roster,hb.roster.roots ▸ card_le_card hb.roots,hb.cover⟩

end
end Flagship.Containers.Routing.Universality.Pivot
