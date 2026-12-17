import FacetSelection

/-!
# Controlling the total insertion cost by descending through the ranks
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b x d : ℝ}

theorem free_sub {G : Finset (Point n)} (hs : F ⊆ G) (hf : Free G C) : Free F C :=
  fun E he => hf E (hs he)

theorem protected_union {G D : Finset (Point n)} (hg : G ⊆ D)
    (h₁ : protectedBy F G b X) (h₂ : protectedBy D D a X) :
    protectedBy (F ∪ D) (F ∪ D) (b+a) X := by
  intro C hc hf
  have hh := free_sub subset_union_right hf
  apply (Nat.cast_le.mpr (touching_union F D C)).trans
  rw [Nat.cast_add]
  exact add_le_add (h₁ C hc (free_sub hg hh)) (h₂ C hc hh)

theorem fail_pair {P Q R : Point n → Prop}
    (h : ∀ X, P X → Q X → R X)
    (hp : avg A (fun B => flag (¬P B)) ≤ a)
    (hq : avg A (fun B => flag (¬Q B)) ≤ b) :
    avg A (fun B => flag (¬R B)) ≤ a+b := by
  apply le_trans _ (add_le_add hp hq)
  rw [← avg_add]
  refine avg_mono fun X _ => ?_
  by_cases hP : P X
  · by_cases hQ : Q X
    · rw [flag_no (not_not.mpr (h X hP hQ))]
      exact add_nonneg (flag_nn _) (flag_nn _)
    rw [flag_yes hQ]
    exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
  rw [flag_yes hP]
  exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))

theorem descend (ha : Uniform A j) (hj : 1 ≤ j) (hs : s+1 ≤ h) (hf : Uniform F (s+1))
    (hb : 0 < b) (hx : 0 ≤ x) (hc : 4*j*h*x ≤ b) (hF : (F.card:ℝ) ≤ b*x^s) :
    ∃ D : Finset (Point n), F ⊆ D ∧ Ranked h D ∧
      avg A (fun B => flag (¬protectedBy D D (((s:ℝ)+1)*b) B)) ≤ s*Real.exp (-2*j) := by
  induction s generalizing F with
  | zero =>
    refine ⟨F,Subset.rfl,fun E he => ⟨by rw [hf _ he]; decide,(hf _ he).le.trans hs⟩,?_⟩
    have hu : ∀ B, protectedBy F F ((((0:ℕ):ℝ)+1)*b) B := by
      intro B C _ _
      have hf' : (touching F C).card ≤ F.card :=
        (card_filter_le _ _).trans ((token_count hf).trans (by simp))
      simpa using (Nat.cast_le.mpr hf').trans hF
    simp only [Nat.cast_zero,zero_add,one_mul] at hu
    simp [hu,avg,flag]
  | succ s ih =>
    obtain ⟨G,hg,hg',hG⟩ := select_faces ha hf hj hb
    have hT : ((tokens F).card:ℝ) ≤ h*(b*x^(s+1)) := by
      apply (Nat.cast_le.mpr (token_count hf)).trans
      rw [Nat.cast_mul]
      exact mul_le_mul (Nat.cast_le.mpr hs) hF (by positivity) (by positivity)
    have he : (G.card:ℝ) ≤ b*x^s := by
      apply hg'.trans
      rw [div_le_iff₀ hb]
      apply le_trans (mul_le_mul_of_nonneg_left hT (by positivity))
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ b*x^s by positivity)]
    obtain ⟨D,hd,hd',hD⟩ := ih (by omega) hg he
    refine ⟨F ∪ D,subset_union_left,?_,?_⟩
    · intro E hm
      rcases mem_union.mp hm with hv|hv
      · rw [hf _ hv]
        exact ⟨by omega,hs⟩
      exact hd' _ hv
    have ht := fail_pair (fun _ h₁ h₂ => protected_union hd h₁ h₂) hG hD
    rw [Nat.cast_succ,show ((s:ℝ)+1+1)*b = b+(s+1)*b by ring,add_mul _ _ (Real.exp _),one_mul,
      add_comm ((s:ℝ)*Real.exp _)]
    exact ht

theorem prepare (hn : 0 < n) (ha : Uniform A j) (hj : 1 ≤ j)
    (hh : 0 < h) (hf : Uniform F h)
    (hb : 0 < b) (hx : 0 ≤ x) (hc : 4*j*h*x ≤ b) (hF : (F.card:ℝ) ≤ b*x^(h-1))
    (h₁ : h*b*2^h ≤ a*n) (h₂ : h*Real.exp (-2*j) ≤ d) :
    ∃ D : Finset (Point n), F ⊆ D ∧ Ranked h D ∧
      avg A (fun B => flag (¬Light H D h a B)) ≤ d := by
  have he : h-1+1 = h := Nat.sub_add_cancel hh
  obtain ⟨D,hd,hr,hD⟩ := descend ha hj he.le (by rwa [he]) hb hx hc hF
  rw [← Nat.cast_add_one,he] at hD
  refine ⟨D,hd,hr,?_⟩
  apply le_trans _ (hD.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le h 1)) (Real.exp_pos _).le).trans h₂))
  refine avg_mono fun B _ => ?_
  by_cases hp : protectedBy D D (h*b) B
  · have hl : Light H D h a B := by
      intro C hc hf
      apply (cost_tokens _ _ _ _).trans
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact (mul_le_mul_of_nonneg_right (hp _ hc hf) (by positivity)).trans h₁
    rw [flag_no (not_not.mpr hl)]; exact flag_nn _
  rw [flag_yes hp]
  exact flag_le _

end
end Typical.Survival
