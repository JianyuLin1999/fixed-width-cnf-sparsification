import SixtyFiveCap

/-!
# Extending a balanced trace with a variable exceptional weight
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- If the total pool weight plus the exceptional weight is below two,
a donor outside the exceptions must contain the whole sample. -/
theorem HalfSample.capture_sum (h : HalfSample f A) (a : Family W w f T)
    (hp : RowAt f J P)
    (hs : A ⊆ J) (hd : Disjoint P A)
    {U : Finset V} (hu : mass w U + extra W w f J P < 2) :
    ∃ v ∈ pool W f J P, v ∉ U ∧ A ⊆ omissions f J v := by
  by_contra! hh
  obtain ⟨B,hb,C,hc,hn,h⟩ := h
  let D := pool W f J P
  have h₀ (v) (hv : v ∈ D) (hv' : v ∉ U) :
      2 * ((B ∩ omissions f J v).card + (C ∩ omissions f J v).card) ≤
        B.card + C.card := by
    have ht := hh v hv hv'
    let R := omissions f J v
    by_cases he : (A ∩ R).Nonempty
    · have hl : (A ∩ R).card < A.card :=
        card_lt_card ⟨inter_subset_left,fun t => ht (t.trans inter_subset_right)⟩
      have hw := h _ ((hp.neighbor hv).1.tri_trace hs (card_pos.mpr he) hl)
      rwa [← inter_assoc,inter_eq_left.mpr hb,← inter_assoc,inter_eq_left.mpr hc] at hw
    have hd' : Disjoint A R := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp he)
    change 2 * ((B ∩ R).card + (C ∩ R).card) ≤ _
    rw [disjoint_iff_inter_eq_empty.mp (hd'.mono_left hb),
      disjoint_iff_inter_eq_empty.mp (hd'.mono_left hc),card_empty]
    omega
  let n : ℝ := B.card + (C.card:ℝ)
  have h₁ : n ≤ ∑ v ∈ D, w v *
      (((B ∩ omissions f J v).card:ℝ) + (C ∩ omissions f J v).card) := by
    simp only [mul_add,sum_add_distrib]
    exact add_le_add (a.count hp (hb.trans hs) (hd.mono_right hb))
      (a.count hp (hc.trans hs) (hd.mono_right hc))
  have h₂ : 2*n ≤ extra W w f J P*n + mass w (D ∩ U)*n := by
    refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    change _ ≤ mass w D*n + mass w (D ∩ U)*n
    have eq : D ∩ U = D.filter (fun v => v ∈ U) := by ext;simp
    rw [eq,mass,mass,sum_filter,sum_mul,sum_mul,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    · have ht : ((B ∩ omissions f J v).card:ℝ) + (C ∩ omissions f J v).card ≤ n := by
        unfold n
        exact_mod_cast add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_left)
      nlinarith only [mul_le_mul_of_nonneg_left ht (a.pos v)]
    · have ht : 2 * (((B ∩ omissions f J v).card:ℝ) + (C ∩ omissions f J v).card) ≤ n := by
        unfold n
        exact_mod_cast h₀ v hv ‹_›
      nlinarith only [mul_le_mul_of_nonneg_left ht (a.pos v)]
  have hw : mass w (D ∩ U) ≤ mass w U := a.mono inter_subset_right
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  rw [←add_mul] at h₂
  linarith only [le_of_mul_le_mul_right h₂ hn',hw,hu]

theorem Family.union_mass (a : Family W w f T) (U D : Finset V) :
    mass w (U ∪ D) ≤ mass w U + mass w D := by
  have h : 0 ≤ mass w (U ∩ D) := sum_nonneg fun v _ => a.pos v
  have he : mass w (U ∪ D) + mass w (U ∩ D) = mass w U + mass w D :=
    sum_union_inter
  linarith only [h,he]

theorem Family.seven_or_eight (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f B) (hl : 7 ≤ B.card) (hu : B.card ≤ 8)
    (hz : left W w f T B < 4) : HalfSample f B := by
  rcases hl.eq_or_lt with h|h
  · exact a.balance_seven ho hs h.symm hz
  refine HalfSample.single (Subset.rfl : B ⊆ B) (card_pos.mp (by omega)) ?_
  intro R hR
  have := a.four_below_three (J:=R) (by linarith only [hz,a.price_drop hR])
  rw [inter_eq_right.mpr hR.sub.1]
  omega

theorem HalfSample.extend (h : HalfSample f A) (a : Family W w f T)
    (hp : RowAt f J P) (hx : extra W w f J P < 3/2)
    (hs : A ⊆ J) (hd : Disjoint P A) (hi : i ∈ J \ P) :
    ∃ R, RowAt f J R ∧ Disjoint P R ∧ i ∈ R ∧ A ⊆ R := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨v,hv,hv',he⟩ := h.capture_sum a hp hs hd
    (U:=pool W f J P ∩ f i) (by linarith only [a.missing_cost hp hi hn,hx])
  obtain ⟨hr,hd'⟩ := hp.neighbor hv
  exact ⟨_,hr,hd',mem_omissions.mpr ⟨hi,fun h => hv' (mem_inter.mpr ⟨hv,h⟩)⟩,he⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
