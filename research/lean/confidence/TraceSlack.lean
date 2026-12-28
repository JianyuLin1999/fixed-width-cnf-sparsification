import TraceClasses

/-!
# Counting slack only where a disjoint partner is possible
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem singleton_left (ho : ∀ i, Pure H W w T (f i)) (i : I) :
    left W w f T {i} = 0 := by
  have hh : core W f {i} = f i := by
    refine Subset.antisymm (core_in (mem_singleton_self _)) ?_
    exact fun x hx => mem_core.mpr ⟨(ho i).1 hx,by simpa using hx⟩
  rw [left,hh,mass,(ho i).2.1,sub_self]

theorem Failure.piece_count (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) : P.card ≤ 2^⌊left W w f T P⌋₊ := by
  obtain ⟨hn,hs,_⟩ := traceParts_info hp
  have ht : left W w f T P < m := by
    linarith only [a.joint_drop hw hr hc ho hi hp,a.cap]
  have hk : ⌊left W w f T P⌋₊ < m := (Nat.floor_lt (a.fam.remaining hn)).mpr ht
  exact hl _ hk _ hs (Nat.lt_floor_add_one _)

theorem Failure.disjoint_full (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J)
    (hp : P ∈ unpaid H W w f J i)
    (hq : Q ∈ unpaid H W w f J i) (hd : Disjoint (purchase W f i P) (purchase W f i Q)) (hm : m ≤ 5) : Q.card = 2^⌊left W w f T Q⌋₊ := by
  have hh := a.disjoint_price hw hr hc ho hi hp hq hd
  have hq' := (mem_filter.mp hq).1
  have hn := (traceParts_info hq').1
  have hx := a.piece_count hw hr hc ho hl hi hq'
  obtain ⟨j,hj⟩ := hn
  by_cases ht : Q = {j}
  · rw [ht,card_singleton,singleton_left ho]; norm_num
  have hl₁ : 1 < Q.card := by
    by_contra! he
    exact ht (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa using he)).symm
  have hu : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  have hz : ⌊left W w f T Q⌋₊ < 2 := (Nat.floor_lt (a.fam.remaining ⟨j,hj⟩)).mpr
    (by push_cast;linarith only [hu,hh,a.cap])
  have : 2^⌊left W w f T Q⌋₊ ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem Failure.opposite_limit (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J)
    (hj : j ∈ J) (hne : i ≠ j) : (opposite f J i j).card ≤ 2^(m-3) := by
  have hm := a.four_le hw hr hc ho
  refine hl (m-3) (by omega) _ (filter_subset _ _) ?_
  rw [Nat.cast_sub (by omega : 3 ≤ m)]
  push_cast
  linarith only [a.opposite_drop hw hr hc ho hi hj hne,a.cap]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
