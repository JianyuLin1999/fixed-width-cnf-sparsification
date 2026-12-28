import SeventeenSupport

/-!
# Accounting on seven labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

structure Seven (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (Q : Finset I) : Prop where
  fam : Family W w f T
  size : Q.card = 7
  low : left W w f T Q < 7/2
  small : ∀ R, RowAt f Q R → R.card ≤ 4
  three : ∀ R ⊆ Q, 3 ≤ R.card → 2 < left W w f T R
  sep : Separated w f Q

theorem Failure.seven (a : Failure W w f T J 4) (ho : ∀ i, Pure H W w T (f i))
    (hn : J.card = 17) (hq : RowAt f J Q) (he : Q.card = 7) (hz : left W w f T Q < 7/2) :
    Seven W w f T Q := by
  refine ⟨a.fam,he,hz,?_,fun R hs h => a.fam.three_strict ho
    (a.separated.sub (hs.trans hq.sub.1)) h,a.separated.sub hq.sub.1⟩
  intro R hR
  obtain ⟨v,hv⟩ := hR.witness
  have hs : RowAt f J (omissions f J v) := by
    obtain ⟨i,hi,hi'⟩ := hR.some_out
    obtain ⟨j,hj⟩ := hR.ne
    rw [←hv] at hi' hj
    refine ⟨⟨filter_subset _ _,fun h => hi' (mem_omissions.mpr
      ⟨hi,(mem_omissions.mp (h (hq.sub.1 hi))).2⟩)⟩,
      ⟨j,mem_omissions.mpr ⟨hq.sub.1 (mem_omissions.mp hj).1,(mem_omissions.mp hj).2⟩⟩,v,rfl⟩
  have h := a.four_inter hn hq hs (by
    intro e
    rw [omissions_inside hq.sub.1,←e,inter_self] at hv
    exact hR.sub.2 hv.subset)
  rw [←hv,omissions_inside hq.sub.1]
  exact h

namespace Seven
variable {A B : Finset I}
def bill (W : Finset V) (w : V → ℝ) (f : I → Finset V) (Q : Finset I)
    (g : Finset I → ℝ) :=
  ∑ v ∈ living W f Q, w v * g (omissions f Q v)

def ask (A B R : Finset I) : ℝ :=
  if Disjoint A R then ((B ∩ R).card : ℝ) else 0

def buy (B R : Finset I) : ℝ := ((B \ R).card : ℝ)
def diff (B R : Finset I) : ℝ := ((B ∩ R).card : ℝ) * ((B \ R).card : ℝ)

theorem billed (a : Seven W w f T Q) {g h : Finset I → ℝ}
    (hb : ∀ R, RowAt f Q R → g R ≤ h R) :
    bill W w f Q g ≤ bill W w f Q h :=
  sum_le_sum fun _ hv => mul_le_mul_of_nonneg_left (hb _ (mem_filter.mp hv).2) (a.fam.pos _)

theorem bill_add (g h : Finset I → ℝ) :
    bill W w f Q (fun R => g R + h R) = bill W w f Q g + bill W w f Q h := by
  simp only [bill,mul_add,sum_add_distrib]

theorem bill_mul (c : ℝ) (g : Finset I → ℝ) :
    bill W w f Q (fun R => c * g R) = c * bill W w f Q g := by
  unfold bill
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem bill_sum {M : Type*} (D : Finset M) (g : M → Finset I → ℝ) :
    bill W w f Q (fun R => ∑ i ∈ D, g i R) = ∑ i ∈ D, bill W w f Q (g i) := by
  simp only [bill,mul_sum]
  rw [sum_comm]

theorem units (a : Seven W w f T Q) (hr : RowAt f Q A) (hs : B ⊆ Q) (hd : Disjoint A B) :
    (B.card : ℝ) ≤ bill W w f Q (ask A B) := by
  calc
    _ = ∑ _i ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ B, mass w ((living W f Q).filter fun v =>
        Disjoint A (omissions f Q v) ∧ i ∈ omissions f Q v) :=
      sum_le_sum fun _ hi => a.fam.row_pay hr
        (mem_sdiff.mpr ⟨hs hi,fun h => disjoint_left.mp hd h hi⟩)
    _ = _ := by
      simp only [mass,sum_filter,bill]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : Disjoint A (omissions f Q v)
      · simp only [h,true_and,ask,if_true,←sum_filter,sum_const,nsmul_eq_mul]
        rw [show B.filter (· ∈ omissions f Q v) = B ∩ omissions f Q v by ext; simp,mul_comm]
      simp [ask,h]

theorem purchases (a : Seven W w f T Q) (hs : B ⊆ Q) :
    bill W w f Q (buy B) ≤ B.card * left W w f T Q := by
  calc
    _ = ∑ i ∈ B, mass w ((living W f Q).filter fun v => v ∈ f i) := by
      simp only [bill,mass,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have he : B \ omissions f Q v = B.filter fun i => v ∈ f i := by
        ext i
        by_cases hi : i ∈ B
        · simp [hi,mem_omissions,hs hi]
        simp [hi]
      simp only [buy,he,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ _i ∈ B, left W w f T Q := by
      refine sum_le_sum fun i hi => ?_
      refine le_trans (a.fam.mono (S:= f i \ core W f Q) ?_) ?_
      · intro v hv
        obtain ⟨hv,hvi⟩ := mem_filter.mp hv
        exact mem_sdiff.mpr ⟨hvi,(living_mem hv).2⟩
      have h : mass w (f i \ core W f Q) + mass w (core W f Q) ≤ T :=
        (sum_sdiff (core_in (hs hi))).trans_le (a.fam.weight i)
      unfold left
      linarith only [h]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
