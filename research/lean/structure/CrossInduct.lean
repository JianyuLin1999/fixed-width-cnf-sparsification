import CrossRate

/-!
# Induction on the maximum size of a crossing trace
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


def start (d m : ℕ) : ℝ := 10 + 4*(d:ℝ) + 6*m

theorem start_pos (d m : ℕ) : 0 < start d m := by unfold start; positivity

theorem floor_time (hq : 0 < q) : 4*d*q ≤ start d m * q := by
  apply mul_le_mul_of_nonneg_right _ hq.le
  unfold start
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem first (h : ChainOnEdges H) (hb : Based H W)
    (hq : 0 < q) (ht : 10*q ≤ t) (ht' : t ≤ 1) : Pays H W q t 2 := by
  have hu : 5*q ≤ 1/2 := by linarith
  have hc : 12*(8*q)/35 ≤ chance (5*q) := by
    apply le_trans _ (chance_lower (by positivity))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu hq.le]
  obtain ⟨G,hg,hg'⟩ := chain_short h hb hq (by linarith : 6*q ≤ 8*q)
    (by positivity) hc (by linarith : 5*q+5*(8*q)/8 ≤ t)
  refine ⟨G,hg,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*q)
  linarith

theorem zero_le_cost (hb : Based H W) (ht : 0 ≤ t) : 0 ≤ loss (odds t) H W := by
  obtain ⟨hz,he⟩ := log_okay (fun E hh => (hb E hh).1) ht W
  have he' : law W t (okay H) ≤ 1 := by
    nth_rw 1 [←law_const W t 1]
    exact law_mono ht (by intro X _; unfold okay; split <;> norm_num)
  linarith [Real.log_nonpos hz.le he']

theorem integral (hb : Based H W) (hq : 0 < q) (hs : Sparse H d)
    (hd : Depth H (m+1)) (ht : start d m * q < t) (ht' : t ≤ 1)
    (ih : ∀ u, start d m * q ≤ u → u ≤ 1 → Good V d m q u) :
    ∃ G, Covers G H ∧ (t-start d m*q) * bill q G ≤ 3*q * loss (odds t) H W := by
  have h0 := mul_pos (start_pos d m) hq
  obtain ⟨G,hg,h⟩ := on_interval hb hq hs hd h0 (floor_time hq) ht
    (fun u hu hu' => ih u hu (hu'.trans ht'))
  exact ⟨G,hg,h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (zero_le_cost hb h0.le)) (by positivity))⟩

theorem inductive_bound (hq : 0 < q) (m : ℕ) :
    ∀ t, start d m*q ≤ t → t ≤ 1 → Good V d m q t := by
  induction m with
  | zero =>
    intro t ht ht' H W hb _ hd
    refine first (base hd) hb hq (le_trans (mul_le_mul_of_nonneg_right ?_ hq.le) ht) ht'
    unfold start
    simp
  | succ m ih =>
    intro t ht ht' H W hb hs hd
    have he : start d (m+1) = start d m + 6 := by unfold start; push_cast; ring
    rw [he] at ht
    obtain ⟨G,hg,h⟩ := integral hb hq hs hd (by linarith : start d m*q < t) ht' ih
    have hc : 0 ≤ bill q G := by rw [bill_sum]; exact sum_nonneg fun _ _ => by positivity
    refine ⟨G,hg,?_⟩
    have h0 : 6*q ≤ t - start d m*q := by linarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*q)
    exact le_trans (by linarith : 3*q*(2*bill q G) ≤ 6*q*bill q G)
      ((mul_le_mul_of_nonneg_right h0 hc).trans h)

end
end Flagship.Containers.Routing.Cross
