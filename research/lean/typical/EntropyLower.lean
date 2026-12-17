import CatalogueRate

/-!
# Strong converse for exact projected formulas over biased independent clause bits
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable {w : ℕ} {P : ℝ}

def Low (b w : ℕ) (L P : ℝ) (x : Edge n k → Bool) :=
  ∃ (Y : Type) (F : CNF (Fin n ⊕ Y)), Width F w ∧
    (Flagship.Projected.active F).card ≤ b ∧ Proj F = {y | Sat (formula x) y} ∧
    (F.card:ℝ)*alphabetPrice n k w L ≤ P*n.choose k

theorem low_count (b : ℕ) (hl : 0 < alphabetPrice n k w L) :
    (univ.filter (Low (n:=n) (k:=k) b w L P)).card ≤
      (Budget.catalogue n b w ⌊P*n.choose k/alphabetPrice n k w L⌋₊).card := by
  apply card_le_card_of_injOn (fun x => solutions (edges n k) (host x))
  · intro x hx
    obtain ⟨Y,F,hw,hb,he,hf⟩ := (mem_filter.mp hx).2
    have ht : F.card ≤ ⌊P*n.choose k/alphabetPrice n k w L⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hl).mpr hf)
    have hs : ProjectedDictionary.points (Proj F) = solutions (edges n k) (host x) := by
      ext u
      rw [ProjectedDictionary.mem_points,he]
      exact ProjectedDictionary.input_sat _ u
    exact mem_image.mpr ⟨Proj F,book_mem hw ht hb,hs⟩
  exact ((ExactDictionary.host_injective n k).comp raw_input_injective).injOn

theorem entropy_pos (hp : 0 < p) (ho : p < 1) : 0 < entropy p :=
  (start p hp ho).ppos.trans_eq (initial_entropy hp ho)

theorem entropy_lower (hk : 1 ≤ k) (hw : k ≤ w) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ n b : ℕ,
      2*k ≤ n → ((min b (n^k):ℕ):ℝ) ≤ (n:ℝ)*exp L →
      ((bitLaw p hp ho).iid _).Pr
        (Low (n:=n) (k:=k) b w L (entropy p-ε)) ≤ 2 * exp (-c*n.choose k) := by
  let H := entropy p
  have hH : 0 < H := entropy_pos hp ho
  obtain ⟨η,hη,h⟩ := exists_between (show (0:ℝ) < min (ε/3) (H/3) by positivity)
  rw [lt_min_iff] at h
  let P := H-3*η
  have hP : 0 < P := by unfold P;linarith [h.2]
  obtain ⟨c,hc,hc'⟩ := surprise_bits hp ho hη
  refine ⟨min c η,lt_min hc hη,?_⟩
  filter_upwards [catalogue_rate hk hw hη hP,eventually_gt_atTop (0:ℝ)] with L ht hl
  intro n b hn hb
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hprice : 0 < alphabetPrice n k w L :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hn'))
      (mul_pos (by exact_mod_cast hk.trans hw) hl)
  have hcat : ((univ.filter (Low (n:=n) (k:=k) b w L P)).card:ℝ) ≤
      exp ((P+η)*n.choose k) := by
    apply (Nat.cast_le.mpr (low_count b hprice)).trans
    exact ht n b _ hn hb ((le_div_iff₀ hprice).mp (Nat.floor_le (by positivity)))
  have hm := hc' (Edge n k)
  rw [edge_count] at hm
  have hmass := family_mass _ _ hcat hm
  apply le_trans _ (hmass.trans ?_)
  · apply Law.pr_le
    rintro x ⟨Y,F,hF,hb',he',hc''⟩
    exact ⟨Y,F,hF,hb',he',hc''.trans (mul_le_mul_of_nonneg_right
      (show entropy p-ε ≤ P by unfold P H;linarith [h.1]) (by positivity))⟩
  rw [two_mul]
  apply add_le_add
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  rw [exp_le_exp]
  change (P+η)*(n.choose k:ℝ) + -(H-η)*n.choose k ≤ _
  unfold P
  linarith [mul_le_mul_of_nonneg_right (min_le_right c η) (Nat.cast_nonneg (α:=ℝ) (n.choose k))]

end
end Typical.Boxes
