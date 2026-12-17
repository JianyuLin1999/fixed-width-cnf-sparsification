import CrossInduct

/-!
# Independence tails and simultaneous fingerprints at a price independent of rank
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


def scale (d : ℕ) : ℝ := 16 + 40*(d:ℝ)

theorem price (hs : Sparse H d) (hb : Based H W) (hq : 0 < q)
    (ht : scale d*q ≤ t) (ht' : t ≤ 1) :
    ∃ G, Covers G H ∧ t * bill q G ≤ 4*q * loss (odds t) H W := by
  have h : ∃ G, Covers G H ∧ (3*t/4)*bill q G ≤ 3*q*loss (odds t) H W := by
    cases d with
    | zero =>
      have hf : 16*q ≤ t := by simpa [scale] using ht
      have hh := chance_lower (show 0 ≤ t/4 by linarith)
      have h4 : 2*q ≤ chance (t/4) * chance 2 := by
        have h2 : 8*q/3 ≤ t/4 / (t/4+1) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left (show t/4 ≤ 1/4 by linarith) hq.le]
        have h3 := mul_le_mul (h2.trans hh) prob (by norm_num) (chance_nn (by linarith))
        linarith
      obtain ⟨G,hg,hg'⟩ := chain_price (base hs.depth) hb
        (by linarith : 0 < t/4) (by norm_num) hq h4 (by linarith : t/4 < t)
      have hn := zero_le_cost hb (show 0 ≤ t/4 by linarith)
      have hu : 0 ≤ (t-t/4)*bill q G := by
        have hb' : 0 ≤ bill q G := by rw [bill_sum]; exact sum_nonneg fun _ _ => by positivity
        exact mul_nonneg (by linarith) hb'
      have hh' := mul_le_mul_of_nonneg_right prob hu
      refine ⟨G,hg,?_⟩
      linarith [mul_nonneg hq.le hn,mul_nonneg hq.le (zero_le_cost hb (by linarith : 0 ≤ t))]
    | succ m =>
      have he : scale (m+1) = 4 * start (m+1) m := by unfold scale start; push_cast; ring
      rw [he] at ht
      have h0 := mul_pos (start_pos (m+1) m) hq
      obtain ⟨G,hg,hg'⟩ := integral hb hq hs hs.depth (by linarith : start (m+1) m*q < t)
        ht' (inductive_bound hq m)
      refine ⟨G,hg,(mul_le_mul_of_nonneg_right (by linarith) ?_).trans hg'⟩
      rw [bill_sum]
      exact sum_nonneg fun _ _ => by positivity
  obtain ⟨G,hg,hh⟩ := h
  exact ⟨G,hg,by linarith⟩

theorem sparse_tail (hs : Sparse H d) (hb : Based H W)
    (hq : 0 < q) (hp : scale d*q ≤ p) (hu : p ≤ 1) (hy : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by unfold scale; positivity) hp
  have hm : Antitone (okay H) := by
    intro X Y hs
    by_cases h : Legal H Y
    · simp [okay,h,h.mono hs]
    · simp only [okay,if_neg h]; split <;> norm_num
  have ht : chance p ≤ p := by unfold chance; linarith [Real.add_one_le_exp (-p)]
  apply (compare_at hp₀.le hu hp₀.le ht W hm).trans
  obtain ⟨hz,he⟩ := log_okay (fun E hh => (hb E hh).1) hp₀.le W
  rw [← Real.log_le_iff_le_exp hz,he,neg_le_neg_iff,div_le_iff₀ (by positivity)]
  obtain ⟨G,hg,hc⟩ := price hs hb hq hp hu
  exact (mul_le_mul_of_nonneg_left (hy _ hg) hp₀.le).trans (by rwa [mul_comm _ (4*q)])

theorem sparse_maps (h : Sparse H d)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1) (U : Finset V) :
    Maps H U q δ (4*scale d) := by
  apply section_maps (by unfold scale; positivity) (show δ ≤ 4 by linarith) hq hd
  intro hh S W _ _ hl
  have hb : Based (residual H S W) W := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    obtain ⟨he,hs⟩ := mem_filter.mp he
    refine ⟨sdiff_nonempty.mpr (hl E he),?_⟩
    intro v hm
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hm
    exact (mem_union.mp (hs hv)).resolve_left hv'
  exact price (h.rest S W) hb hq le_rfl (by linarith)

end
end Flagship.Containers.Routing.Cross
