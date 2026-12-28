import TraceDeletion

/-!
# The number of labels omitting a varying vertex
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q : Finset I} {i j : I} {r q m : ℕ}

/-- A bound on omission multiplicities in the varying ground set. -/
def rareRows (W : Finset V) (f : I → Finset V) (J : Finset I) (r : ℕ) : Prop :=
  ∀ v ∈ living W f J, (omissions f J v).card ≤ r

theorem rareRows.restrict (h : rareRows W f J r) (hs : P ⊆ J) : rareRows W f P r := by
  intro v hv
  refine le_trans (card_le_card ?_) (h v (living_sub hs hv))
  exact fun _ hi => mem_omissions.mpr ⟨hs (mem_omissions.mp hi).1,(mem_omissions.mp hi).2⟩

theorem rareRows.row (h : rareRows W f J r) (ho : ∀ i, Pure H W w T (f i))
    (hp : RowAt f J P) : P.card ≤ r := by
  obtain ⟨v,hv⟩ := hp.witness
  obtain ⟨i,hi,hn⟩ := hp.some_out
  have hh : v ∈ f i := by
    by_contra ht
    exact hn (hv ▸ mem_omissions.mpr ⟨hi,ht⟩)
  rw [←hv]
  exact h v (mem_filter.mpr ⟨(ho i).1 hh,by rwa [hv]⟩)

/-- Outside the row each label omits a unit in the pool. No point can
supply more than r labels. -/
theorem rareRows.pool (h : rareRows W f J r) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hp : RowAt f J P) :
    (J.card : ℝ) ≤ P.card + extra W w f J P * r :=
  a.cover hp fun _ hu _ => by exact_mod_cast h.row ho hu

theorem rareRows.drop (h : rareRows W f J r) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hp : RowAt f J P)
    (hr : 0 < r) (hq : q * r ≤ J.card) :
    left W w f T P + q ≤ left W w f T J + 1 := by
  have he : (q : ℝ) * r ≤ (J.card : ℝ) := by exact_mod_cast hq
  have hb : (P.card : ℝ) ≤ r := by exact_mod_cast h.row ho hp
  have hh : (q : ℝ) - 1 ≤ extra W w f J P := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ) by exact_mod_cast hr)
    linarith only [he,hb,h.pool a ho hp]
  linarith only [left_drop (T:=T) hp hh]

/-- Counting omissions over the full varying set bounds the price
of every pair of labels. -/
theorem rareRows.pair (h : rareRows W f J r) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : P ⊆ J) (hp : P.card = 2)
    (hr : 0 < r) (hj : 3 * r ≤ J.card) :
    2 * left W w f T P ≤ left W w f T J := by
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp hp
  have hi : i ∈ ({i,j} : Finset I) := by simp
  have hj' : j ∈ ({i,j} : Finset I) := by simp
  let L := living W f J
  let α := mass w (L \ f j)
  have hc : left W w f T {i,j} ≤ α := by
    rw [←active_left ho hi]
    refine a.mono fun v hv => ?_
    obtain ⟨hv,hvi⟩ := mem_inter.mp hv
    refine mem_sdiff.mpr ⟨living_sub hs hv,?_⟩
    obtain ⟨k,hk⟩ := (mem_filter.mp hv).2.ne
    obtain ⟨hk,hn⟩ := mem_omissions.mp hk
    rcases mem_insert.mp hk with rfl|hk
    · exact (hn hvi).elim
    exact (mem_singleton.mp hk) ▸ hn
  have eq (k) (hk : k ∈ J) : mass w (L \ f k) = α :=
    add_right_cancel ((joint_omitted ho hk).trans (joint_omitted ho (hs hj')).symm)
  have hsum : (J.card : ℝ) * α ≤ r * mass w L := by
    calc
      _ = ∑ k ∈ J, mass w (L \ f k) := by rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
      _ ≤ r * mass w L := by
        rw [incidences (Subset.rfl : J ⊆ J),mul_comm,mass,sum_mul]
        refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.pos v)
        exact_mod_cast (card_le_card inter_subset_right).trans (h v hv)
  have hα : 0 ≤ α := sum_nonneg fun v _ => a.pos v
  have hg : (3 : ℝ) * r ≤ J.card := by exact_mod_cast hj
  have hh : α + left W w f T J = mass w L := joint_omitted ho (hs hj')
  rw [←hh] at hsum
  have ht : 2 * α ≤ left W w f T J := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ) by exact_mod_cast hr)
    linarith only [hsum,mul_le_mul_of_nonneg_right hg hα]
  linarith only [hc,ht]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
