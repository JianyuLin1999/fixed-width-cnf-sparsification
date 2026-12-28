import TraceSixteen

/-!
# Omitted neighbors at weighted degree below two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i j : I} {m : ℕ}
variable {u₀ v₀ x y z : V}

/-- The two unit charges cannot fit disjointly inside the neighborhood. -/
theorem claw_meet (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J)
    (hd : deg H (living W f J) w v₀ < 2)
    (hi : i ∈ J) (hi' : v₀ ∈ f i) (hj : j ∈ J) (hj' : v₀ ∈ f j) :
    ∃ x ∈ adj H (living W f J) v₀, x ∉ f i ∧ x ∉ f j := by
  let N := adj H (living W f J) v₀
  have ha : 1 ≤ mass w (N \ f i) := omitted_neighbors_unit hw hr hc ho hv hi hi'
  have hb : 1 ≤ mass w (N \ f j) := omitted_neighbors_unit hw hr hc ho hv hj hj'
  by_contra hh
  have he : Disjoint (N \ f i) (N \ f j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hh ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2⟩
  have hh' : mass w (N \ f i) + mass w (N \ f j) ≤ mass w N :=
    disjoint_charge hw he sdiff_subset sdiff_subset
  change mass w N < 2 at hd
  linarith only [ha,hb,hh',hd]

theorem claw_nonedge (ho : ∀ i, Pure H W w T (f i))
    (hx : x ∉ f i) (hy : y ∉ f i) : ({x,y} : Finset V) ∉ H := by
  intro he
  obtain ⟨u,hu,hu'⟩ := touches.mp (ho i).2.2 _ he
  rcases mem_insert.mp hu with rfl|hu
  · exact hx hu'
  exact hy ((mem_singleton.mp hu) ▸ hu')

theorem Failure.claw_outside (a : Failure W w f T J m)
    (hv : v₀ ∈ living W f J) (hx : x ∈ living W f J) :
    ∃ i ∈ J, v₀ ∈ f i ∧ x ∈ f i := by
  obtain ⟨i,hi,hv',hx'⟩ := a.outside_two (mem_filter.mp hv).2 (mem_filter.mp hx).2
  exact ⟨i,hi,by_contra fun hn => hv' (mem_omissions.mpr ⟨hi,hn⟩),
    by_contra fun hn => hx' (mem_omissions.mpr ⟨hi,hn⟩)⟩

/-- The mean omitted neighbor mass exceeds one half, so a neighbor
with frequency above one quarter is needed at weighted degree below two. -/
theorem Failure.claw_neighbor (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J)
    (hd : deg H (living W f J) w v₀ < 2) :
    ∃ x ∈ adj H (living W f J) v₀, 1/4 < freq f J x := by
  let N := adj H (living W f J) v₀
  have hp := (mem_filter.mp hv).2
  have hl : (J.card:ℝ) - (omissions f J v₀).card ≤
      ∑ i ∈ J, ∑ x ∈ N \ f i, w x := by
    rw [←Nat.cast_sub (card_le_card hp.sub.1),←card_sdiff_of_subset hp.sub.1]
    calc
      _ = ∑ _i ∈ J \ omissions f J v₀, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ J \ omissions f J v₀, ∑ x ∈ N \ f i, w x := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        exact omitted_neighbors_unit hw hr hc ho hv hi
          (by_contra fun hh => hn (mem_omissions.mpr ⟨hi,hh⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun _ _ _ => sum_nonneg fun x _ => (hw x).le
  rw [sum_sdiff_freq f a.labels] at hl
  by_contra! hh
  have he : (∑ x ∈ N, freq f J x * w x) ≤ (1/4) * deg H (living W f J) w v₀ := by
    rw [deg,mul_sum]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hh x hx) (hw x).le
  have ht := mul_lt_mul_of_pos_left (he.trans_lt (by linarith only [hd] :
    (1/4) * deg H (living W f J) w v₀ < 1/2)) a.labels
  linarith only [a.row_half hp,hl,ht]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
