import ExplicitGeometry
import KPrefix
namespace ExplicitCNF
open Finset Phase3.StandardModel Phase9.LocalBarrier ExactWidth.Prefix
open scoped Classical
set_option linter.unusedSectionVars false
variable {F X : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X] {k : ℕ}
noncomputable def seeds (r : ℕ) (B : Finset F) : Finset (Fin (r+1) → F) :=
  (B ×ˢ (univ : Finset (Fin r → F))).map (Fin.snocEquiv fun _ : Fin (r+1) => F).toEmbedding

theorem card_seeds (r : ℕ) (B : Finset F) :
    (seeds r B).card = B.card * Fintype.card F ^ r := by simp [seeds]

theorem mem_seeds {r : ℕ} (B : Finset F) (f : Fin (r+1) → F) :
    f ∈ seeds r B ↔ f (Fin.last r) ∈ B := by
  change _ ∈ Finset.map _ _ ↔ _
  simp only [Finset.mem_map_equiv, Finset.mem_product, Fin.snocEquiv_symm_apply,
    Finset.mem_univ, and_true]

noncomputable def letters (x : X ↪ F) (W : Finset (Fin k → F)) := W.image (graph x)
noncomputable def used (x : X ↪ F) (W : Finset (Fin k → F)) :=
  W.biUnion (fun f => (graph x f).powersetCard k)
noncomputable def holes (x : X ↪ F) (W : Finset (Fin k → F)) :=
  level (V:=X × F) k \ used x W

theorem card_letters (x : X ↪ F) (W : Finset (Fin k → F)) (hk : k ≤ Fintype.card X) :
    (letters x W).card = W.card := card_image_of_injective _ (graph_inj x hk)

theorem card_used (x : X ↪ F) (W : Finset (Fin k → F)) :
    (used x W).card = W.card * (Fintype.card X).choose k := by
  classical
  unfold used
  rw [card_biUnion]
  · simp [card_powersetCard, Nat.mul_comm]
  · intro f _ g _ h
    apply Finset.disjoint_left.mpr
    intro e ef eg
    rw [mem_powersetCard] at ef eg
    exact h (eq_of_common x ef.2.ge ef.1 eg.1)

theorem used_sub (x : X ↪ F) (W : Finset (Fin k → F)) :
    used x W ⊆ level (V:=X × F) k := by
  intro e he
  obtain ⟨f,_,he⟩ := mem_biUnion.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩

theorem holes_width (x : X ↪ F) (W : Finset (Fin k → F)) :
    ∀ e ∈ holes x W, e.card=k := fun _ h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2

theorem holes_safe (x : X ↪ F) (W : Finset (Fin k → F)) :
    ∀ Z ∈ letters x W, ∀ e ∈ holes x W, ¬ e ⊆ Z := by
  intro z hz e he sub
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨f,hf,mem_powersetCard.mpr ⟨sub,holes_width x W e he⟩⟩)

theorem holes_dense (x : X ↪ F) (W : Finset (Fin k → F))
    (half : 2*W.card ≤ Fintype.card F ^ k) :
    (level (V:=X × F) k).card ≤ 2*(holes x W).card := by
  have all := card_le_card (used_sub x (univ : Finset (Fin k → F)))
  rw [card_used, card_univ, Fintype.card_fun, Fintype.card_fin] at all
  have h := Nat.mul_le_mul_right ((Fintype.card X).choose k) half
  rw [Nat.mul_assoc] at h
  have b := h.trans all
  unfold holes
  have eq := card_sdiff_add_card_eq_card (used_sub x W)
  rw [card_used] at eq
  omega

theorem half_seeds (r : ℕ) (B : Finset F) (b : 2*B.card ≤ Fintype.card F) :
    2*(seeds r B).card ≤ Fintype.card F ^ (r+1) := by
  rw [card_seeds, ←Nat.mul_assoc, pow_succ']
  exact Nat.mul_le_mul_right _ b

theorem third_seeds (r : ℕ) (B : Finset F) (b : Fintype.card F ≤ 3*B.card) :
    Fintype.card F ^ (r+1) ≤ 3*(seeds r B).card := by
  rw [card_seeds, ←Nat.mul_assoc, pow_succ']
  exact Nat.mul_le_mul_right _ b

end ExplicitCNF
