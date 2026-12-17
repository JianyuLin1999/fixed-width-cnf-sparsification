import MaximalHit

/-!
# Matching attacks in every rank, including mixed lists
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}


theorem avoids_join (A F B : Finset (Point n)) :
    avoids A (F ∪ B) = avoids (avoids A F) B := by
  ext X
  simp only [avoids,mem_filter,Free,mem_union]
  exact ⟨fun ⟨a,p⟩ => ⟨⟨a,fun E e => p E (.inl e)⟩,fun E e => p E (.inr e)⟩,
    fun ⟨⟨a,p⟩,q⟩ => ⟨a,fun E e => e.elim (p E) (q E)⟩⟩

theorem repeat_ban (hA : A ⊆ layer j H) (hi : i ≤ j)
    (hc : c*(layer i H).card ≤ j.choose i) (m : ℕ) :
    ∃ F ⊆ layer i H, F.card ≤ m ∧
      ((avoids A F).card:ℝ) ≤ Real.exp (-(m*c))*A.card := by
  induction m generalizing A with
  | zero =>
    exact ⟨∅,empty_subset _,le_rfl,by simp [avoids];exact card_filter_le _ _⟩
  | succ m ih =>
    by_cases h : A.Nonempty
    · obtain ⟨E,hE,he⟩ := ban_one hA h hi hc
      obtain ⟨F,hF,hc',hb⟩ := ih ((filter_subset _ _).trans hA : avoids A {E} ⊆ layer j H)
      refine ⟨{E} ∪ F,union_subset (singleton_subset_iff.mpr hE) hF,
        (card_union_le _ _).trans (by rw [card_singleton];omega),?_⟩
      rw [avoids_join]
      refine (hb.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans_eq ?_
      rw [←mul_assoc,←Real.exp_add,Nat.cast_succ]
      congr 2
      ring
    exact ⟨∅,empty_subset _,Nat.zero_le _,by simp [not_nonempty_iff_eq_empty.mp h,avoids]⟩

def Allowed (h : ℕ) (m : ℕ → ℕ) (H : Graph n 2) (F : Finset (Point n)) :=
  Ranked h F ∧ (∀ E ∈ F, E ∈ layer E.card H) ∧
    ∀ i, (F.filter (fun E => E.card = i)).card ≤ m i

theorem Allowed.add {m' : ℕ → ℕ} (hf : Allowed h m' H F) (hb : B ⊆ layer (h+1) H)
    (hc : B.card ≤ m' (h+1)) : Allowed (h+1) m' H (F ∪ B) := by
  have hs : Uniform B (h+1) := fun E he => uniform_layer _ _ E (hb he)
  refine ⟨(hf.1.mono (Nat.le_succ _)).union (fun E he => by rw [hs E he];omega),?_,?_⟩
  · intro E he
    rcases mem_union.mp he with h|h
    · exact hf.2.1 E h
    rw [hs E h]
    exact hb h
  intro i
  by_cases hi : i = h+1
  · subst i
    refine le_trans (card_le_card ?_) hc
    intro E he
    obtain ⟨hE,hE'⟩ := mem_filter.mp he
    exact (mem_union.mp hE).resolve_left fun hh => by have := (hf.1 E hh).2;omega
  refine le_trans (card_le_card ?_) (hf.2.2 i)
  intro E he
  obtain ⟨hE,hE'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_union.mp hE).resolve_right fun he => hi (hE'.symm.trans (hs E he)),hE'⟩

end
end Typical.Survival
