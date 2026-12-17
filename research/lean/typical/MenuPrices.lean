import PaidCover

/-!
# One minimization problem for all mixed-rank quotas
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


def quote (n j : ℕ) (m : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | h+1 => quote n j m h + m (h+1)*unitPrice n j (h+1)

variable {v : ℕ → ℕ}

theorem quote_bound (hf : Ranked h F)
    (hc : ∀ i, (F.filter (fun E => E.card = i)).card ≤ v i) (j : ℕ) :
    tick F j ≤ quote n j v h := by
  induction h generalizing F with
  | zero =>
    have h : F = ∅ := eq_empty_of_forall_notMem fun E he => by have := hf E he;omega
    simp [h,tick,toll,quote]
  | succ h ih =>
    let B := F.filter (fun E => E.card = h+1)
    let G := F.filter (fun E => E.card ≠ h+1)
    have he : F = G ∪ B := by
      ext E
      simp only [G,B,mem_union,mem_filter]
      tauto
    have hr : Ranked h G := by
      intro E hE
      obtain ⟨he,hne⟩ := mem_filter.mp hE
      have := hf E he
      omega
    have hu : Uniform B (h+1) := fun _ he => (mem_filter.mp he).2
    have hd : tick G j ≤ quote n j v h := ih hr fun i =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hc i)
    rw [he,tick,quote]
    apply (toll_union (by positivity) G B).trans
    rw [toll_uniform hu]
    have hx := factor_pos (h+1)
    exact add_le_add hd (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc _)) (by positivity))

theorem menu_upper (hA : A ⊆ layer j H) (hj : h ≤ j)
    (hc : ∀ i, 0 < i → i ≤ h → c*unitPrice n j i * (layer i H).card ≤ j.choose i)
    (v : ℕ → ℕ) :
    ∃ F, Allowed h v H F ∧
      ((avoids A F).card:ℝ) ≤ Real.exp (-(c*quote n j v h))*A.card := by
  induction h with
  | zero =>
    exact ⟨∅,⟨by simp [Ranked],by simp,by simp⟩,by simp [avoids,quote];exact card_filter_le _ _⟩
  | succ h ih =>
    obtain ⟨F,hF,h₁⟩ := ih (by omega) (fun i hi hi' => hc i hi (by omega))
    obtain ⟨B,hB,hc',h₂⟩ := repeat_ban ((filter_subset _ _).trans hA : avoids A F ⊆ layer j H)
      hj (hc _ (by omega) le_rfl) (v (h+1))
    refine ⟨F ∪ B,hF.add hB hc',?_⟩
    rw [avoids_join]
    apply (h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)).trans_eq
    rw [←mul_assoc,←Real.exp_add,quote]
    congr 2
    ring

end
end Typical.Survival
