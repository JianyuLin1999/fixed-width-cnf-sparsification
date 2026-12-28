import QuadAxesBudget

/-!
# Every small trace lies on a side and inherits its missing coordinates
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B C X Y : Finset I}

theorem QuadLow.container (a : QuadLow W w f T Q) (hr : RowAt f Q R)
    (hs : R.card ≤ 4) : ∃ A ∈ quadAll f Q, R ⊆ A := by
  by_contra! h
  have h₂ : 2 ≤ R.card := by
    by_contra! ht
    obtain ⟨i,hi⟩ := hr.ne
    obtain ⟨A,ha,hi'⟩ := a.has_side (hr.sub.1 hi)
    have hu := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (show R.card ≤ ({i}:Finset I).card by rw [card_singleton];omega)
    exact h A ha (hu ▸ singleton_subset_iff.mpr hi')
  have h₁ := a.fam.cover hr (b:=4) (fun S hS hd => by
    refine Nat.cast_le.mpr ((a.small S hS).resolve_right fun he => ?_) |>.trans_eq ?_
    · exact h (Q \ S) (a.compl S (mem_quadAll.mpr ⟨hS,he⟩)) (fun _ hi =>
        mem_sdiff.mpr ⟨hr.sub.1 hi,disjoint_left.mp hd hi⟩)
    norm_num)
  rw [a.size] at h₁
  push_cast at h₁
  have h₃ : (R.card:ℝ) ≤ 4 := by exact_mod_cast hs
  have hu := left_drop (W:=W) (w:=w) (T:=T) hr (le_refl _)
  have h₄ : R.card ≤ 2 := by
    by_contra! ht
    linarith only [a.three R hr.sub.1 ht,h₁,h₃,hu,a.low]
  have h₅ : (R.card:ℝ) ≤ 2 := by exact_mod_cast h₄
  have := a.fam.cut_base (a.sep.sub hr.sub.1) (by linarith only [hu,h₁,h₅,a.low])
  omega

theorem QuadLow.raise_missing (a : QuadLow W w f T Q) (ha : A ∈ quadAll f Q)
    (d : OctAxes f A D) (hr : RowAt f A R) :
    (octMiss D R).card + 1 ≤ (octMiss (quadAll f Q) R).card := by
  let E := octMiss (quadAll f Q) R
  have hu : Q \ A ∈ E := mem_filter.mpr ⟨a.compl A ha,disjoint_left.mpr
    fun _ hi hi' => (mem_sdiff.mp hi).2 (hr.sub.1 hi')⟩
  have hs : octMiss D R ⊆ (E.erase (Q \ A)).image (fun C => A ∩ C) := by
    intro B hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    obtain ⟨hb,he⟩ := d.half B hb
    obtain ⟨C,hc,hc'⟩ := a.lift ha hb he
    have hn : C ≠ Q \ A := by
      intro h
      rw [h,disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right] at hc'
      rw [←hc',card_empty] at he
      omega
    refine mem_image.mpr ⟨C,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hc,?_⟩⟩,hc'⟩
    refine disjoint_left.mpr fun i hi hi' => disjoint_left.mp hd ?_ hi'
    rw [←hc']
    exact mem_inter.mpr ⟨hr.sub.1 hi',hi⟩
  have ht := (card_le_card hs).trans card_image_le
  rw [card_erase_of_mem hu] at ht
  have : 0 < E.card := card_pos.mpr ⟨_,hu⟩
  change (octMiss D R).card + 1 ≤ E.card
  omega

theorem OctAxes.miss_power (d : OctAxes f A D) (b : Octet W w f T A)
    (c : CubeSix A D) (hr : RowAt f A R) :
    1 ≤ (octMiss D R).card ∧ 8 ≤ R.card * 2 ^ (octMiss D R).card := by
  by_cases he : R.card = 4
  · have hh : A \ R ∈ octMiss D R :=
      mem_filter.mpr ⟨d.opp R (d.four b hr he),disjoint_sdiff_self_right.symm⟩
    have ht := card_pos.mpr (show (octMiss D R).Nonempty from ⟨_,hh⟩)
    refine ⟨ht,?_⟩
    have hu := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ (octMiss D R).card from ht)
    rw [he]
    omega
  have hs := b.small _ hr
  have hn := b.no_three hr
  have ht := d.two_missing b c hr (by omega)
  refine ⟨by omega,?_⟩
  by_cases h₂ : R.card = 2
  · have hu := Nat.pow_le_pow_right (n:=2) (by decide) ht
    rw [h₂]
    omega
  obtain ⟨i,hi⟩ := hr.ne
  have h₁ := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (show R.card ≤ ({i}: Finset I).card by rw [card_singleton];omega)
  have h₃ : octMiss D R = octAway D i := by
    rw [←h₁]
    simp [octMiss,octAway]
  rw [h₃,d.away_size (hr.sub.1 hi),←h₁,card_singleton]
  decide

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
