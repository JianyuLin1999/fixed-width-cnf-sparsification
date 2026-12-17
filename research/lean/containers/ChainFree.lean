import ChainBranch

/-!
# Constant-intensity integer-cover tails and fingerprints without a rank parameter
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem chain_tail (h : ChainOnEdges H) (hb : Based H W)
    (hq : 0 < q) (hp : 6*q ≤ p) (hu : p ≤ 1) (hy : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  obtain ⟨a,ha,hc,ht⟩ := inner_time hp₀ hu
  have hm : Antitone (okay H) := by
    intro X Y hs
    by_cases h : Legal H Y
    · simp [okay,h,h.mono hs]
    · simp only [okay,if_neg h]; split <;> norm_num
  apply (compare_at hp₀.le hu (by positivity) ht W hm).trans
  obtain ⟨hz,he⟩ := log_okay (fun E hh => (hb E hh).1)
    (show 0 ≤ a + 5*p/8 by positivity) W
  rw [← Real.log_le_iff_le_exp hz,he,neg_le_neg_iff,div_le_iff₀ (by positivity)]
  obtain ⟨G,hg,hb⟩ := chain_short h hb hq hp ha hc (le_refl _)
  exact (mul_le_mul_of_nonneg_left (hy _ hg) hp₀.le).trans (by rwa [mul_comm _ (4*q)])

theorem chain_maps (h : ChainOnEdges H)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1) (U : Finset V) :
    Maps H U q δ 24 := by
  rw [show (24:ℝ) = 4*6 by norm_num]
  apply section_maps (by norm_num) (show δ ≤ 4 by linarith) hq hd
  intro hh S W _ _ hl
  have hb : Based (residual H S W) W := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    obtain ⟨he,hs⟩ := mem_filter.mp he
    refine ⟨sdiff_nonempty.mpr (hl E he),?_⟩
    intro v hm
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hm
    exact (mem_union.mp (hs hv)).resolve_left hv'
  exact chain_small (h.branch S W) hb hq le_rfl (by linarith)

theorem linear_tail (h : LinearEdges H) (hb : Based H W)
    (hq : 0 < q) (hp : 6*q ≤ p) (hu : p ≤ 1) (hy : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) :=
  chain_tail h.chain hb hq hp hu hy

theorem linear_maps (h : LinearEdges H)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1) (U : Finset V) :
    Maps H U q δ 24 :=
  chain_maps h.chain hq hd hd' U

end Shadow

end
end Flagship.Containers.Routing
