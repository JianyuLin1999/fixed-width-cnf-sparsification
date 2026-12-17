import HalfCost
import CloneSections

/-!
# Integral prices as a lower envelope over covers
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


def value (w : V → ℝ) (H : Graph V) : ℝ :=
  sInf {t | ∃ G, Covers G H ∧ price w G = t}

omit [DecidableEq V] in
theorem at_constant (q : ℝ) (H : Graph V) : value (fun _ => q) H = τ q H := rfl

omit [DecidableEq V] in
theorem attained (hb : Based H W) (w : V → ℝ) :
    ∃ G, Covers G H ∧ price w G = value w H ∧
    ∀ A, Covers A H → value w H ≤ price w A := by
  let B := W.powerset.powerset.filter fun G => Covers G H
  have hi (A : Graph V) (ha : Covers A H) : A ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,ha⟩
    intro F hf
    obtain ⟨-,E,he,hs⟩ := ha.2 F hf
    exact mem_powerset.mpr (hs.trans (hb E he).2)
  have hh : H ∈ B := hi H ⟨fun E he => ⟨E,he,Subset.rfl⟩,
    fun E he => ⟨(hb E he).1,E,he,Subset.rfl⟩⟩
  obtain ⟨G,hg,hm⟩ := exists_min_image B (price w) ⟨H,hh⟩
  have ha := (mem_filter.mp hg).2
  have he : value w H = price w G := by
    refine IsLeast.csInf_eq ⟨⟨G,ha,rfl⟩,?_⟩
    rintro _ ⟨A,hc,rfl⟩
    exact hm A (hi A hc)
  exact ⟨G,ha,he.symm,fun A hc => he.trans_le (hm A (hi A hc))⟩

omit [DecidableEq V] in
theorem min_price (hb : Based H W) (w : V → ℝ) (hg : Covers G H) :
    value w H ≤ price w G :=
  (attained hb w).choose_spec.2.2 G hg

omit [DecidableEq V] in
theorem pay (hb : Based H W) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hg : ∀ E ∈ H, ∃ F ∈ G, F.Nonempty ∧ F ⊆ E) : value w H ≤ price w G := by
  let A := G.filter (fun F => F.Nonempty ∧ ∃ E ∈ H, F ⊆ E)
  have ha : Covers A H := by
    refine ⟨fun E he => ?_,fun F hf => (mem_filter.mp hf).2⟩
    obtain ⟨F,hf,hn,hs⟩ := hg E he
    exact ⟨F,mem_filter.mpr ⟨hf,hn,E,he,hs⟩,hs⟩
  refine (min_price hb _ ha).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    prod_nonneg fun v _ => hw v

omit [DecidableEq V] in
theorem cost_scale (hb : Based H W) (hq : 0 ≤ q) (hx : 1 ≤ x) :
    x * τ q H ≤ τ (x*q) H := by
  obtain ⟨G,hg,hc,-⟩ := optimal hb (x*q)
  have hy : 0 ≤ x := by linarith
  rw [←hc]
  refine (mul_le_mul_of_nonneg_left (lower hb q _ hg) hy).trans ?_
  rw [bill_sum,bill_sum,mul_sum]
  refine sum_le_sum fun F hf => ?_
  rw [mul_pow]
  have hn : 0 < F.card := card_pos.mpr (hg.2 F hf).1
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ hx hn.ne') (by positivity)

omit [DecidableEq V] in
theorem mono {w u : V → ℝ} (hb : Based H W) (hw : ∀ v, 0 ≤ w v)
    (h : ∀ v, w v ≤ u v) : value w H ≤ value u H := by
  obtain ⟨G,hg,hc,-⟩ := attained hb u
  rw [←hc]
  exact (min_price hb _ hg).trans (sum_le_sum fun _ _ =>
    prod_le_prod (fun v _ => hw v) (fun v _ => h v))

end
end Flagship.Containers.Routing.Half
