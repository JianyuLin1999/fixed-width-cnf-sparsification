import SixWeights

/-!
# Counting weighted demands in a disjoint pool
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem pooled (hp : a.row A P) (g : Finset I → ℝ) :
    a.bill A (fun R => mark (Disjoint P R) * g R) =
      ∑ v ∈ pool a.W a.f A P, a.w v * g (omissions a.f A v) := by
  have h : pool a.W a.f A P = (living a.W a.f A).filter
      fun v => Disjoint P (omissions a.f A v) := by
    ext v
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨hr,hd⟩ := hp.neighbor h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp h).1).1,hr⟩,hd⟩
    obtain ⟨hv,hd⟩ := mem_filter.mp h
    obtain ⟨hw,hr⟩ := mem_filter.mp hv
    exact hp.in_pool hr hd (mem_filter.mpr ⟨hw,rfl⟩)
  rw [h,sum_filter,bill]
  refine sum_congr rfl fun v _ => ?_
  by_cases hd : Disjoint P (omissions a.f A v) <;> simp [hd]

theorem pool (hp : a.row A P) :
    a.x A P = a.amt A (fun R => Disjoint P R) := by
  simpa [amt,extra,mass,Split.pool] using (a.pooled hp (fun _ => 1)).symm

theorem lower {g : Finset I → Prop} {D : Finset V}
    (h : ∀ v ∈ D, v ∈ living a.W a.f A ∧ g (omissions a.f A v)) :
    mass a.w D ≤ a.amt A g := by
  rw [select]
  exact a.fam.mono fun v hv => mem_filter.mpr (h v hv)

theorem at_point (hp : a.row A P) (hi : i ∈ A) (hi' : i ∉ P) :
    1 ≤ a.amt A (fun R => Disjoint P R ∧ i ∈ R) := by
  refine (a.fam.charge hp hi hi').trans ?_
  apply a.lower
  intro v hv
  rw [← pool_charge hi] at hv
  obtain ⟨hv,hi'⟩ := mem_sdiff.mp hv
  obtain ⟨hr,hd⟩ := hp.neighbor hv
  exact ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hr⟩,
    hd,mem_omissions.mpr ⟨hi,hi'⟩⟩

theorem demand (hp : a.row A P) (hs : B ⊆ A) (hd : Disjoint P B) :
    (B.card:ℝ) ≤ a.bill A (fun R => mark (Disjoint P R) * (B ∩ R).card) := by
  rw [a.pooled hp]
  exact a.fam.count hp hs hd

theorem all_demand (hp : a.row A P) :
    (A.card:ℝ) - P.card ≤ a.bill A (fun R => mark (Disjoint P R) * R.card) := by
  have h := a.demand hp (sdiff_subset : A \ P ⊆ A) disjoint_sdiff_self_right
  rw [card_sdiff_of_subset hp.sub.1,Nat.cast_sub (card_le_card hp.sub.1)] at h
  exact h.trans (a.less fun _ _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) (mark_nn _))

theorem price (hp : a.row A P) {b : ℕ}
    (h : ∀ R, a.row A R → Disjoint P R → R.card ≤ b) :
    (A.card:ℝ) ≤ P.card + a.x A P * b :=
  a.fam.cover hp (fun _ hr hd => Nat.cast_le.mpr (h _ hr hd))

theorem maximum {b : ℕ} (h : ∀ R, a.row A R → R.card ≤ b) :
    (A.card:ℝ) * a.β A ≤ b * (a.β A + a.z A) := by
  rw [a.entries,a.total,a.times]
  exact a.less fun R hr => by rw [mul_one];exact_mod_cast h R hr

theorem miss (hp : a.row A P) (_hs : a.row A S) (hd : Disjoint P S)
    (hi : i ∈ A) (hi' : i ∉ P) (hi'' : i ∉ S) : 1 + a.u A S ≤ a.x A P := by
  refine (add_le_add (a.at_point hp hi hi') (le_refl _)).trans ?_
  rw [a.pool hp,u,amt,amt,amt,a.plus]
  refine a.less fun R _ => ?_
  by_cases h : R = S
  · subst R; simp [hd,hi'']
  by_cases h' : Disjoint P R
  · simp only [no h,yes h',add_zero]
    exact mark_le _
  simp [h,h']

/-! ## Tracking a class and the common omitted weight under restriction -/

theorem lift_bill (hp : P ⊆ A) (g : Finset I → ℝ) (h₀ : g ∅ = 0) (h₁ : g P = 0) :
    a.bill P g = a.bill A (fun R => g (P ∩ R)) := by
  unfold bill
  refine (sum_subset (f:=fun v => a.w v * g (omissions a.f P v)) (living_sub hp)
    (fun v hv hn => ?_)).trans (sum_congr rfl fun v _ => by rw [omissions_inside hp])
  by_cases he : omissions a.f P v = ∅
  · simp [he,h₀]
  by_cases ht : P ⊆ omissions a.f P v
  · rw [show omissions a.f P v = P from Subset.antisymm (filter_subset _ _) ht,h₁,mul_zero]
  exact (hn (mem_filter.mpr ⟨(mem_filter.mp hv).1,
    ⟨⟨filter_subset _ _,ht⟩,nonempty_iff_ne_empty.mpr he,v,rfl⟩⟩)).elim

theorem trace_u (hp : P ⊆ A) (hs : a.row P S) :
    a.u P S = a.amt A (fun R => P ∩ R = S) := by
  exact a.lift_bill hp (fun R => mark (R = S))
    (no (Ne.symm hs.ne.ne_empty)) (no (Ne.symm (ne_of_ssubset hs.sub)))

theorem beta_split (hp : P ⊆ A) (hn : P.Nonempty) :
    a.β A = a.β P + a.amt A (fun R => P ⊆ R) := by
  obtain ⟨i,hi⟩ := hn
  have ht : a.β P = a.bill P (fun R => mark (i ∈ R ∧ R ≠ P)) := by
    rw [a.total_omitted hi,amt]
    exact a.agree fun R hr => by simp [ne_of_ssubset hr.sub]
  rw [a.total_omitted (hp hi),ht,a.lift_bill hp _ (by simp) (by simp),amt,amt,a.plus]
  refine a.agree fun R hr => ?_
  by_cases hs : P ⊆ R
  · simp [hs,hs hi,inter_eq_left.mpr hs]
  have he : P ∩ R ≠ P := fun t => hs (inter_eq_left.mp t)
  simp [hs,he,hi]

theorem beta_full (hp : a.row A P) (hm : ∀ S, a.row A S → P ⊆ S → S = P) :
    a.β A = a.β P + a.u A P := by
  rw [a.beta_split hp.sub.1 hp.ne,u,amt,amt]
  refine congrArg (a.β P + ·) (a.agree fun R hr => ?_)
  exact congrArg mark (propext ⟨hm R hr, fun h => h ▸ Subset.rfl⟩)

theorem beta_lower (hp : a.row A P) : a.β P + a.u A P ≤ a.β A := by
  rw [a.beta_split hp.sub.1 hp.ne]
  exact add_le_add (le_refl _) (a.inc fun R _ h => h ▸ Subset.rfl)

theorem beta_max (hp : a.row A P) (he : ∀ R, a.row A R → R.card ≤ P.card) :
    a.β A = a.β P + a.u A P :=
  a.beta_full hp fun R hr hs => (eq_of_subset_of_card_le hs (he R hr)).symm

theorem beta_big (hp : a.row a.J P) (he : 9 ≤ P.card) :
    a.β a.J = a.β P + a.u a.J P := by
  apply a.beta_full hp
  intro R hr hs
  by_contra h
  have := a.first hp hr (Ne.symm h)
  rw [inter_eq_left.mpr hs] at this
  omega

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
