import BinaryWeight

/-!
# Solution partitions by signed formulas subject to both budgets
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def Sized (D R : ℝ) (G : CNF n) : Prop :=
  width 2 G ∧ (G.card:ℝ) ≤ n*D ∧ ∀ l, (degree G l:ℝ) ≤ R

structure Leaves (S : Set (Assignment n)) (D R : ℝ) (B : Finset (CNF n)) : Prop where
  size : ∀ G ∈ B, Sized D R G
  sound : ∀ G ∈ B, sol G ⊆ S
  complete : ∀ x ∈ S, ∃ G ∈ B, x ∈ sol G
  unique : ∀ F ∈ B, ∀ G ∈ B, ∀ x, x ∈ sol F → x ∈ sol G → F = G

theorem Leaves.join {A B : Finset (CNF n)}
    (h₁ : Leaves (splitAt S i b₁) D R A) (h₂ : Leaves (splitAt S i (!b₁)) D R B) :
    Leaves S D R (A ∪ B) := by
  constructor
  · intro G hg
    exact (mem_union.mp hg).elim (h₁.size G) (h₂.size G)
  · intro G hg
    rcases mem_union.mp hg with h|h
    · exact (h₁.sound G h).trans (split_subset _ _ _)
    · exact (h₂.sound G h).trans (split_subset _ _ _)
  · intro x hx
    by_cases he : x i = b₁
    · obtain ⟨G,hg,h⟩ := h₁.complete x ⟨hx,he⟩
      exact ⟨G,mem_union_left _ hg,h⟩
    obtain ⟨G,hg,h⟩ := h₂.complete x ⟨hx,Bool.eq_not_of_ne he⟩
    exact ⟨G,mem_union_right _ hg,h⟩
  · intro F hf G hg x hx hy
    rcases mem_union.mp hf with hf|hf <;> rcases mem_union.mp hg with hg|hg
    · exact h₁.unique _ hf _ hg x hx hy
    · exact False.elim ((Bool.not_eq_self b₁).mp
        ((h₂.sound G hg hy).2.symm.trans (h₁.sound F hf hx).2))
    · exact False.elim ((Bool.not_eq_self b₁).mp
        ((h₂.sound F hf hx).2.symm.trans (h₁.sound G hg hy).2))
    · exact h₂.unique _ hf _ hg x hx hy

def Attain (S : Set (Assignment n)) (D R z : ℝ) : Prop :=
  ∃ B, Leaves S D R B ∧ (B.card:ℝ) ≤ z

theorem Attain.join {z z₁ z₂ : ℝ} (h₁ : Attain (splitAt S i b₁) D R z₁)
    (h₂ : Attain (splitAt S i (!b₁)) D R z₂) (he : z₁+z₂ ≤ z) :
    Attain S D R z := by
  obtain ⟨A,hA,ha⟩ := h₁
  obtain ⟨B,hB,hb⟩ := h₂
  refine ⟨_, hA.join hB, le_trans ?_ ((add_le_add ha hb).trans he)⟩
  exact_mod_cast card_union_le A B

theorem leaf {z : ℝ} (hs : Region F S) (hw : width 2 F)
    (hst : Stop F S D x) (hz : 1 ≤ z) : Attain S (D+x+1) (8*D+1) z := by
  obtain ⟨y,hy⟩ := hs.present
  have hh := hs.exact hw hy
  refine ⟨{out F S y}, ?_, by simpa using hz⟩
  constructor
  · intro G hg
    rw [mem_singleton.mp hg]
    refine ⟨out_width F S y, ?_, ?_⟩
    · have h : ((out F S y).card:ℝ) ≤ (pairs F S).card + (n:ℝ) := by
        exact_mod_cast out_card F S y
      linarith only [h,hst.1]
    · intro l
      have h : (degree (out F S y) l : ℝ) ≤ degree (pairs F S) l + (1:ℝ) := by
        exact_mod_cast out_degree F S y l
      exact h.trans (add_le_add_left (hst.2 l) _)
  · exact fun G hg => by rw [mem_singleton.mp hg,hh]
  · exact fun x hx => ⟨_,mem_singleton_self _,hh.symm ▸ hx⟩
  · exact fun _ hf _ hg _ _ _ => (mem_singleton.mp hf).trans (mem_singleton.mp hg).symm

end
end Flagship.Binary
