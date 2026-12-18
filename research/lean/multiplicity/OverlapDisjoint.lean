import OverlapEndpoint

/-!
# In a partition the saving per block is at most two divided by the block size
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

open Filter Topology

theorem Scheme.max_saving (h : Scheme C s) (hb : 0 < b) : s ≤ t := by
  let z : Word t b := fun _ => ⟨0,hb⟩
  have hm : read (filled z) ∈ covered C := h.exact_cover.symm ▸ legal _
  obtain ⟨j,hj⟩ := hm
  obtain ⟨J,he,_⟩ := face hj (h.sound j) (h.narrow j) (h.budget j)
  simpa [he] using card_le_card (subset_univ J)

theorem slope_bound (a : ℝ) (h : ∀ y : ℝ, 1 ≤ y → y^s ≤ (1-a+a*y)^t) :
    (s:ℝ) ≤ a*t := by
  let f := fun y : ℝ => (1-a+a*y)^t - y^s
  have hf : HasDerivAt f (a*t-s) 1 := by
    have hh := ((((hasDerivAt_id' (1:ℝ)).const_mul a).const_add (1-a)).pow t).sub
      ((hasDerivAt_id' (1:ℝ)).pow s)
    convert hh using 1
    all_goals (first | rfl | simp [mul_comm])
  have h₀ : 0 ≤ a*t-s := by
    apply ge_of_tendsto hf.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with y hy
    change (0:ℝ) < y at hy
    have hs := h (1+y) (le_add_of_nonneg_right hy.le)
    have he : f 1 = 0 := by simp [f]
    rw [smul_eq_mul,he,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hy.le) (sub_nonneg.mpr hs)
  exact sub_nonneg.mp h₀

theorem Scheme.disjoint (h : Scheme C s) (hb : 0 < b) (hl : Bounded C 1) :
    s*b ≤ 2*t := by
  have hh := slope_bound (s:=s) (t:=t) (2/(b:ℝ))
    (fun y hy => by simpa using h.normal hl hb zero_le_one hy)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hb'] at hh
  exact_mod_cast hh

end
end Flagship.Binary.Multiplicity
