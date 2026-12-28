import TraceOverlap

/-!
# The product bound for purchases sharing less than one unit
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

theorem smallOverlap_sub (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hq : Q ∈ traceParts W f J i) (hd : mass w (purchase W f i P ∩ purchase W f i Q) < 1) :
    Q ⊆ smallOverlap W w f J i P := by
  intro k hk
  rw [purchase_eq ho hi hq hk] at hd
  exact mem_filter.mpr ⟨(traceParts_info hq).2.1 hk,hd⟩

theorem Failure.overlap_limit (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) :
    2 * 2^⌊left W w f T P⌋₊ * (smallOverlap W w f J i P).card ≤ 2^m := by
  let r := ⌊left W w f T P⌋₊
  have h := a.fam.overlap_drop hw hr hc ho hi hp hb
  have hf : (r:ℝ) ≤ left W w f T P := Nat.floor_le (a.fam.remaining (traceParts_info hp).1)
  have ht := a.fam.remaining (show (smallOverlap W w f J i P).Nonempty from
    ⟨i,smallOverlap_own W w f hi P⟩)
  have hm : r < m := by
    exact_mod_cast (show (r:ℝ) < m by linarith only [a.cap,h,hf,ht])
  have hb' := hl (m-(r+1)) (by omega) _ (show smallOverlap W w f J i P ⊆ J from
    filter_subset _ _) (by
      rw [Nat.cast_sub (by omega : r+1 ≤ m),Nat.cast_add,Nat.cast_one]
      linarith only [h,a.cap,hf])
  refine (Nat.mul_le_mul_left _ hb').trans ?_
  change 2 * 2^r * _ ≤ _
  rw [mul_comm 2,←pow_succ,←pow_add,Nat.add_sub_of_le hm]

theorem Failure.overlap_price (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) (hq : Q ∈ unpaid H W w f J i)
    (hd : mass w (purchase W f i P ∩ purchase W f i Q) < 1) :
    ⌊left W w f T P⌋₊ + ⌊left W w f T Q⌋₊ + 2 ≤ m := by
  have hq' := (mem_filter.mp hq).1
  obtain ⟨k,hk⟩ := (traceParts_info hq').1
  have h₁ := a.fam.overlap_drop hw hr hc ho hi hp hb
  have h₂ := trace_nested_price a.fam (smallOverlap_sub ho hi hq' hd)
    (smallOverlap_own W w f hi P)
  rw [purchase_eq ho hi hq' hk] at h₂
  have h₃ := trace_one_side hw hr hc ho hi ((traceParts_info hq').2.1 hk) (unpaid_out hq hk)
    a.fam.inj
  refine Nat.le_of_lt_succ ?_
  apply (Nat.cast_lt (α:=ℝ)).mp
  push_cast
  linarith only [a.cap,h₁,h₂,h₃,Nat.floor_le (a.fam.remaining (traceParts_info hp).1),
    Nat.floor_le (a.fam.remaining (traceParts_info hq').1)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
