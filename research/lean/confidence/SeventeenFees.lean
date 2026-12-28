import SeventeenCharges

/-!
# Prices and directed differences as sums over traces
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

def exactFee (A R : Finset I) : ℕ := if R = A then 1 else 0

def paidFee (i : I) (R : Finset I) : ℕ := if i ∈ R then 0 else 1

def omitFee (i : I) (R : Finset I) : ℕ := if i ∈ R then 1 else 0

theorem Family.fees_le (a : Family W w f T) {g h : Finset I → ℕ}
    (hle : ∀ S, RowAt f Q S → g S ≤ h S) :
    fees W w f Q g ≤ fees W w f Q h := by
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.pos v)
  exact_mod_cast hle _ (mem_filter.mp hv).2

theorem SixChoice.buy (_a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ Q) :
    fees W w f Q (paidFee i) = left W w f T Q := by
  have he : living W f Q ∩ f i = (living W f Q).filter (fun v => v ∈ f i) := by ext; simp
  rw [←active_left ho hi,he]
  simp [fees,paidFee,hi,mass,sum_filter]

theorem SixChoice.omit_fee (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ Q) :
    fees W w f Q (omitFee i) < 30/11 := by
  have h := a.omit_bound ho hi
  rw [show living W f Q \ f i = (living W f Q).filter (fun v => v ∉ f i) by ext; simp] at h
  simpa [fees,omitFee,hi,mass,sum_filter] using h

theorem SixChoice.large_fee (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 3) :
    2/3 < fees W w f Q (exactFee A) := by
  simpa [fees,exactFee,block3,mass,sum_filter] using a.block_mass ho ha he

theorem SixChoice.difference (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ Q) (hj : j ∈ Q) (hn : i ≠ j) :
    1 < fees W w f Q (edgeFee {i} j) := by
  have hs : f i \ f j ⊆ (living W f Q).filter fun v =>
      Disjoint {i} (omissions f Q v) ∧ j ∈ omissions f Q v := by
    intro v hv
    obtain ⟨hu,hw⟩ := mem_sdiff.mp hv
    have hk := mem_omissions.mpr (show j ∈ Q ∧ v ∉ f j from ⟨hj,hw⟩)
    have ht : i ∉ omissions f Q v := fun h => (mem_omissions.mp h).2 hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(ho i).1 hu,
      ⟨⟨filter_subset _ _,fun hm => ht (hm hi)⟩,⟨j,hk⟩,v,rfl⟩⟩,disjoint_singleton_left.mpr ht,hk⟩
  simpa [fees,edgeFee,mass,sum_filter] using
    ((a.bad.separated.sub a.row.sub.1 i hi j hj hn).trans_le (a.bad.fam.mono hs))

theorem SixChoice.no_twins (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (hb : RowAt f Q B) (hr : RowAt f Q R)
    (he : A.card = 3) (hf : B.card = 3) (hg : R.card = 3)
    (hab : A ≠ B) (har : A ≠ R) (hbr : B ≠ R)
    (hi : i ∈ A ∩ B) (hj : j ∈ A ∩ B) (hir : i ∈ R) (hjr : j ∈ R) (hne : i ≠ j) : False := by
  have h := a.bad.fam.fees_le (Q:=Q)
    (g:=fun S => exactFee A S + exactFee B S + exactFee R S + edgeFee {i} j S)
    (h:=omitFee j) (by
      intro S _
      obtain ⟨hi,hb'⟩ := mem_inter.mp hi
      obtain ⟨hj,hc'⟩ := mem_inter.mp hj
      by_cases h : S = A
      · simp [h,exactFee,edgeFee,omitFee,hi,hj,hab,har]
      by_cases h' : S = B
      · simp [h',exactFee,edgeFee,omitFee,hb',hc',Ne.symm hab,hbr]
      by_cases h'' : S = R
      · simp [h'',exactFee,edgeFee,omitFee,hir,hjr,Ne.symm har,Ne.symm hbr]
      by_cases hu : j ∈ S <;> simp [exactFee,edgeFee,omitFee,h,h',h'',hu]
      split <;> decide)
  simp only [fees_add] at h
  linarith only [h,a.omit_fee ho (hr.sub.1 hjr),a.large_fee ho ha he,a.large_fee ho hb hf,
    a.large_fee ho hr hg,a.difference ho (hr.sub.1 hir) (hr.sub.1 hjr) hne]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
