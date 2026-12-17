import Mathlib

/-!
# Finite probe counting for typical representations

Each point x requires the set of input edges incidence(x). A probe is
a word with replacement sampled from a set of candidate points. We count
sample words directly, including every multiplicity.
-/

namespace Typical
open Finset
open scoped Classical
noncomputable section

variable {X E : Type*} [DecidableEq E] {v L q e : ℕ}

/-- All words of v independent draws with replacement. -/
def probes (v : ℕ) (A : Finset X) : Finset (Fin v → X) :=
  Fintype.piFinset fun _ => A

@[simp] theorem mem_probes {A : Finset X} {y : Fin v → X} :
    y ∈ probes v A ↔ ∀ i, y i ∈ A := Fintype.mem_piFinset

@[simp] theorem card_probes (v : ℕ) (A : Finset X) : (probes v A).card = A.card^v := by
  simp [probes, Fintype.card_piFinset]

def observed (inc : X → Finset E) (y : Fin v → X) : Finset E :=
  univ.biUnion fun i => inc (y i)

theorem mem_observed {inc : X → Finset E} {y : Fin v → X} {z : E} :
    z ∈ observed inc y ↔ ∃ i, z ∈ inc (y i) := by simp [observed]

def misses (inc : X → Finset E) (D : Finset E) (x : X) : ℕ :=
  (inc x \ D).card

theorem no_hit_count (inc : X → Finset E) (A : Finset X) (v : ℕ) (z : E) :
    ((probes v A).filter fun y => z ∉ observed inc y).card =
      (A.filter fun x => z ∉ inc x).card^v := by
  rw [← card_probes]
  congr 1
  ext y
  simp [mem_observed, forall_and]

/-- A single binomial term bounds the chance that one new observation
discovers a specified edge that all the previous draws missed. -/
theorem binomial_term (a b v : ℕ) :
    (v+1) * (a^v * b) ≤ (a+b)^(v+1) := by
  rw [Nat.add_comm a b, add_pow]
  have h := single_le_sum
    (f := fun i : ℕ => b^i * a^(v+1-i) * ((v+1).choose i : ℕ))
    (fun _ _ => Nat.zero_le _) (show 1 ∈ range (v+1+1) by simp)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

variable [Fintype E]

theorem misses_sum (inc : X → Finset E) (A : Finset X) (D : Finset E) :
    ∑ x ∈ A, misses inc D x =
      ∑ z : E, if z ∉ D then (A.filter fun x => z ∈ inc x).card else 0 := by
  have hx (x : X) : misses inc D x = ∑ z : E,
      if z ∉ D then (if z ∈ inc x then 1 else 0) else 0 := by
    rw [← sum_filter, sum_boole, Nat.cast_id]
    unfold misses
    congr 1
    ext z
    simp [and_comm]
  simp_rw [hx]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_ite_irrel, sum_boole, Nat.cast_id, sum_const_zero]

/-- A finite version of the missing-edge expectation. The denominator
v+1 is sufficient for the asymptotic application. -/
theorem discovery (inc : X → Finset E) (A : Finset X) (v : ℕ) :
    (v+1) * (∑ y ∈ probes v A, ∑ x ∈ A, misses inc (observed inc y) x) ≤
      Fintype.card E * A.card^(v+1) := by
  simp_rw [misses_sum]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _z : E, A.card^(v+1) := by
      apply sum_le_sum
      intro z _
      rw [← sum_filter, sum_const, smul_eq_mul, no_hit_count]
      have hp : (A.filter fun x => z ∉ inc x).card + (A.filter fun x => z ∈ inc x).card =
          A.card := (Nat.add_comm _ _).trans (card_filter_add_card_filter_not _)
      exact (binomial_term _ _ v).trans_eq (congrArg (fun a => a^(v+1)) hp)
    _ = _ := by simp

def close (inc : X → Finset E) (D : Finset E) (L : ℕ) (A : Finset X) : Finset X :=
  A.filter fun x => misses inc D x ≤ L

/-- At least half of the probe words allow at least half of A to have
at most L missing edges. Both halves are counted with integer rounding. -/
theorem many_probes (inc : X → Finset E) (A : Finset X) (ha : A.Nonempty)
    (hv : 4 * Fintype.card E ≤ (v+1) * (L+1)) :
    A.card^v ≤ 2 * ((probes v A).filter fun y =>
      A.card ≤ 2 * (close inc (observed inc y) L A).card).card := by
  let bad := (probes v A).filter fun y =>
    ¬ A.card ≤ 2 * (close inc (observed inc y) L A).card
  have row (y : Fin v → X) (hy : y ∈ bad) :
      A.card * (L+1) ≤ 2 * ∑ x ∈ A, misses inc (observed inc y) x := by
    let D := observed inc y
    let B := A.filter fun x => ¬ misses inc D x ≤ L
    have hpart : (close inc D L A).card + B.card = A.card :=
      card_filter_add_card_filter_not _
    have hh : ¬ A.card ≤ 2 * (close inc D L A).card := (mem_filter.mp hy).2
    have hmany : A.card ≤ 2 * B.card := by omega
    have hsum : B.card * (L+1) ≤ ∑ x ∈ A, misses inc D x := by
      calc
        _ = ∑ _x ∈ B, (L+1) := by simp
        _ ≤ ∑ x ∈ B, misses inc D x := by
          apply sum_le_sum
          intro x hx
          exact Nat.succ_le_iff.mpr (not_le.mp (mem_filter.mp hx).2)
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    exact (Nat.mul_le_mul_right _ hmany).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsum)
  have aggregate : bad.card * (A.card * (L+1)) ≤
      2 * ∑ y ∈ probes v A, ∑ x ∈ A, misses inc (observed inc y) x := by
    rw [mul_sum]
    calc
      _ = ∑ _y ∈ bad, A.card * (L+1) := by simp
      _ ≤ ∑ y ∈ bad, 2 * ∑ x ∈ A, misses inc (observed inc y) x := sum_le_sum row
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hhalf : 2 * bad.card ≤ A.card^v := by
    have hp := card_pos.mpr ha
    apply Nat.le_of_mul_le_mul_right (c := A.card * ((v+1)*(L+1))) _ (by positivity)
    calc
      _ = 2*(v+1) * (bad.card * (A.card * (L+1))) := by ring
      _ ≤ 2*(v+1) * (2 * ∑ y ∈ probes v A, ∑ x ∈ A, misses inc (observed inc y) x) :=
        Nat.mul_le_mul_left _ aggregate
      _ = 4 * ((v+1) * ∑ y ∈ probes v A, ∑ x ∈ A, misses inc (observed inc y) x) := by ring
      _ ≤ 4 * (Fintype.card E * A.card^(v+1)) := Nat.mul_le_mul_left _ (discovery inc A v)
      _ = (4 * Fintype.card E) * A.card^(v+1) := by ring
      _ ≤ ((v+1)*(L+1)) * A.card^(v+1) := Nat.mul_le_mul_right _ hv
      _ = _ := by ring
  have hpart := card_filter_add_card_filter_not (s := probes v A)
    (fun y => A.card ≤ 2 * (close inc (observed inc y) L A).card)
  rw [card_probes] at hpart
  unfold bad at hhalf
  omega

/-! ## Fixed probes and possible inputs -/

def volume (N e : ℕ) : ℕ := ∑ i ∈ range (e+1), N.choose i

def possibilities (N q e : ℕ) : ℕ := 2^(N-q) * volume N e

/-- An exponential estimate for the binomial tail with a free parameter.
For entropy estimates take t equal to the error rate divided by its complement. -/
theorem volume_weighted {N : ℕ} (he : e ≤ N) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (volume N e : ℝ) * t^e ≤ (t+1)^N := by
  rw [volume, Nat.cast_sum, sum_mul, add_pow]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ he)) (by intros; positivity))
  apply sum_le_sum
  intro i hi
  rw [one_pow, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht ht' (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)

/-- For successful probes D⊆H, only the unrevealed ones in the region
need correction. The region is selected from D alone. -/
def decodes (region : Finset E → Finset E) (q e : ℕ) (D H : Finset E) : Prop :=
  D ⊆ H ∧ q ≤ (region D).card ∧ ((H \ D) ∩ region D).card ≤ e

omit [DecidableEq E] in
theorem error_count (e : ℕ) :
    ((univ : Finset (Finset E)).filter fun R => R.card ≤ e).card ≤
      volume (Fintype.card E) e := by
  have h : ((univ : Finset (Finset E)).filter fun R => R.card ≤ e) ⊆
      (range (e+1)).biUnion (fun i => (univ : Finset E).powersetCard i) := by
    intro R hr
    exact mem_biUnion.mpr ⟨R.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hr).2),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans (by simp [volume]))

theorem decode_count (region : Finset E → Finset E) (q e : ℕ) (D : Finset E)
    (I : Finset (Finset E)) (ok : ∀ H ∈ I, decodes region q e D H) :
    I.card ≤ possibilities (Fintype.card E) q e := by
  by_cases hn : I.Nonempty
  · obtain ⟨H0, hh⟩ := hn
    have hs := (ok H0 hh).2.1
    let R := region D
    let encode := fun H : Finset E => (H \ R, (H \ D) ∩ R)
    let errors := (univ : Finset (Finset E)).filter fun M => M.card ≤ e
    have hm : Set.MapsTo encode (I : Set (Finset E)) (↑(Rᶜ.powerset ×ˢ errors)) := by
      intro H hH
      apply mem_product.mpr
      exact ⟨mem_powerset.mpr (fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2),
        mem_filter.mpr ⟨mem_univ _, (ok H hH).2.2⟩⟩
    have hi : Set.InjOn encode (I : Set (Finset E)) := by
      intro H hH H' hH' he
      have outside : H \ R = H' \ R := congrArg Prod.fst he
      have inside : (H \ D) ∩ R = (H' \ D) ∩ R := congrArg Prod.snd he
      ext z
      by_cases hz : z ∈ D
      · exact iff_of_true ((ok H hH).1 hz) ((ok H' hH').1 hz)
      by_cases hr : z ∈ R
      · have hx : z ∈ (H \ D) ∩ R ↔ z ∈ (H' \ D) ∩ R := by rw [inside]
        simpa [hz,hr] using hx
      · have hx : z ∈ H \ R ↔ z ∈ H' \ R := by rw [outside]
        simpa [hr] using hx
    apply (card_le_card_of_injOn encode hm hi).trans
    rw [card_product, card_powerset, card_compl]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hs _))
      (error_count e)
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-! ## The finite recovery interface for Sections 2–4 -/

variable [Fintype X] [DecidableEq X]

def solutions (inc : X → Finset E) (H : Finset E) : Finset X :=
  univ.filter fun x => inc x ⊆ H

def Recovers (inc : X → Finset E) (region : Finset E → Finset E)
    (τ : ℝ) (L q e : ℕ) (H : Finset E) : Prop :=
  ∀ D ⊆ H, τ * (solutions inc H).card ≤
      2 * ((close inc D L (solutions inc H)).card : ℝ) →
    decodes region q e D H

def Useful (τ π : ℝ) (S W : Finset X) : Prop :=
  (W ∩ S).Nonempty ∧ τ * S.card ≤ ((W ∩ S).card : ℝ) ∧
    π * W.card ≤ ((W ∩ S).card : ℝ)

omit [DecidableEq X] [Fintype E] in
theorem success_of_good {inc : X → Finset E} {region : Finset E → Finset E} {τ : ℝ}
    {H : Finset E} (hr : Recovers inc region τ L q e H)
    {A : Finset X} (ha : A ⊆ solutions inc H)
    (hrec : τ * (solutions inc H).card ≤ (A.card : ℝ))
    {y : Fin v → X} (hy : y ∈ probes v A)
    (h : A.card ≤ 2 * (close inc (observed inc y) L A).card) :
    decodes region q e (observed inc y) H := by
  apply hr
  · intro z hz
    obtain ⟨i,hi⟩ := mem_observed.mp hz
    exact (mem_filter.mp (ha (mem_probes.mp hy i))).2 hi
  · have hs : close inc (observed inc y) L A ⊆
        close inc (observed inc y) L (solutions inc H) := by
      intro x hx
      exact mem_filter.mpr ⟨ha (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    exact hrec.trans (by exact_mod_cast h.trans (Nat.mul_le_mul_left 2 (card_le_card hs)))

theorem many_successes {inc : X → Finset E} {region : Finset E → Finset E} {τ π : ℝ}
    {H : Finset E} {W : Finset X} (hr : Recovers inc region τ L q e H)
    (hu : Useful τ π (solutions inc H) W) (hp : 0 ≤ π)
    (hv : 4 * Fintype.card E ≤ (v+1) * (L+1)) :
    π^v * (W.card : ℝ)^v ≤ 2 *
      (((probes v W).filter fun y => decodes region q e (observed inc y) H).card : ℝ) := by
  let A := W ∩ solutions inc H
  have hsub : (probes v A).filter (fun y => A.card ≤ 2 * (close inc (observed inc y) L A).card)
      ⊆ (probes v W).filter (fun y => decodes region q e (observed inc y) H) := by
    intro y hy
    obtain ⟨hmem,hc⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_probes.mpr fun i => (mem_inter.mp (mem_probes.mp hmem i)).1,
      success_of_good hr inter_subset_right hu.2.1 hmem hc⟩
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hu.2.2 v).trans
  exact_mod_cast (many_probes inc A hu.1 hv).trans (Nat.mul_le_mul_left 2 (card_le_card hsub))

/-- Reversing the order of drawing probes and drawing the input.
The probes are sampled from W, which is fixed before H. -/
theorem single_count {inc : X → Finset E} {region : Finset E → Finset E}
    {τ π : ℝ} (hp : 0 ≤ π) (hv : 4 * Fintype.card E ≤ (v+1) * (L+1))
    (W : Finset X) (I : Finset (Finset E))
    (hI : ∀ H ∈ I, Recovers inc region τ L q e H ∧ Useful τ π (solutions inc H) W) :
    π^v * (I.card : ℝ) ≤ 2 * (possibilities (Fintype.card E) q e : ℝ) := by
  by_cases hn : I.Nonempty
  · obtain ⟨H, hh⟩ := hn
    obtain ⟨x, hx⟩ := (hI H hh).2.1
    have hW : (0 : ℝ) < W.card := by
      exact_mod_cast card_pos.mpr (show W.Nonempty from ⟨x, (mem_inter.mp hx).1⟩)
    have flip :
        ∑ H ∈ I, (((probes v W).filter fun y => decodes region q e (observed inc y) H).card : ℝ) =
        ∑ y ∈ probes v W, ((I.filter fun H => decodes region q e (observed inc y) H).card : ℝ) := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_comm]
    apply le_of_mul_le_mul_right _ (pow_pos hW v)
    calc
      _ = ∑ _H ∈ I, π^v * (W.card : ℝ)^v := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ H ∈ I, 2 *
          (((probes v W).filter fun y => decodes region q e (observed inc y) H).card : ℝ) := by
        exact sum_le_sum fun H hh => many_successes (hI H hh).1 (hI H hh).2 hp hv
      _ = 2 * ∑ y ∈ probes v W,
          ((I.filter fun H => decodes region q e (observed inc y) H).card : ℝ) := by
        rw [← mul_sum, flip]
      _ ≤ 2 * ∑ _y ∈ probes v W, (possibilities (Fintype.card E) q e : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro y _
        exact Nat.cast_le.mpr (decode_count region q e (observed inc y) _ fun _ h =>
          (mem_filter.mp h).2)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_probes, Nat.cast_pow]; ring
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

/-! ## Approximate representation by overlapping pieces -/

def distance (U S : Finset X) : ℕ := (S \ U).card + (U \ S).card

def represents (D : Finset (Finset X)) (M : ℕ) (δ : ℝ) (S : Finset X) : Prop :=
  ∃ A ⊆ D, A.card ≤ M ∧ (distance (A.biUnion id) S : ℝ) ≤ δ * S.card

omit [Fintype X] in
theorem useful_member {τ π δ : ℝ} {M : ℕ} (ht : 0 ≤ τ) (hp : 0 ≤ π) (_hd : 0 ≤ δ)
    (hM : (M : ℝ) * (τ + π * (1+δ)) < 1-δ)
    {S : Finset X} (hs : S.Nonempty) {D : Finset (Finset X)}
    (hr : represents D M δ S) : ∃ W ∈ D, Useful τ π S W := by
  obtain ⟨A,ha,hcard,herr⟩ := hr
  let U := A.biUnion id
  have hsplit : ((S \ U).card : ℝ) + (U \ S).card ≤ δ * S.card := by
    unfold distance at herr
    rw [Nat.cast_add] at herr
    exact herr
  have hleft : ((S \ U).card : ℝ) + (U ∩ S).card = S.card := by
    rw [inter_comm U S]
    exact_mod_cast card_sdiff_add_card_inter S U
  have hright : ((U \ S).card : ℝ) + (U ∩ S).card = U.card :=
    by exact_mod_cast card_sdiff_add_card_inter U S
  have lower : (1-δ) * S.card ≤ ((U ∩ S).card : ℝ) := by
    linarith [Nat.cast_nonneg (U \ S).card (α := ℝ)]
  have upper : (U.card : ℝ) ≤ (1+δ) * S.card := by
    linarith [Nat.cast_nonneg (S \ U).card (α := ℝ)]
  by_contra! hno
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hbound (W : Finset X) (hw : W ∈ A) :
      ((W ∩ S).card : ℝ) ≤ τ * S.card + π * U.card := by
    have hsub : W ⊆ U := fun x hx => mem_biUnion.mpr ⟨W,hw,hx⟩
    by_cases hn : (W ∩ S).Nonempty
    · by_cases ht' : τ * S.card ≤ ((W ∩ S).card : ℝ)
      · have hp' : ¬ π * W.card ≤ ((W ∩ S).card : ℝ) :=
          fun hx => hno W (ha hw) ⟨hn, ht', hx⟩
        exact (not_le.mp hp').le.trans
          ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hp).trans
          (le_add_of_nonneg_left (by positivity)))
      · exact (not_le.mp ht').le.trans (le_add_of_nonneg_right (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
      positivity
  have hinc : U ∩ S ⊆ A.biUnion (fun W => W ∩ S) := by
    intro x hx
    obtain ⟨hu,hsx⟩ := mem_inter.mp hx
    obtain ⟨W,hw,hxw⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨W,hw,mem_inter.mpr ⟨hxw,hsx⟩⟩
  have hhit : ((U ∩ S).card : ℝ) ≤ ∑ W ∈ A, ((W ∩ S).card : ℝ) :=
    by exact_mod_cast (card_le_card hinc).trans card_biUnion_le
  apply (not_le_of_gt (mul_lt_mul_of_pos_right hM hs0))
  calc
    _ ≤ _ := lower.trans hhit
    _ ≤ ∑ _W ∈ A, (τ * S.card + π * U.card) := sum_le_sum hbound
    _ = (A.card : ℝ) * (τ * S.card + π * U.card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (τ * S.card + π * ((1+δ) * S.card)) := by gcongr
    _ = _ := by ring

def exceptional (inc : X → Finset E) (region : Finset E → Finset E)
    (τ : ℝ) (L q e : ℕ) : Finset (Finset E) :=
  univ.filter fun H => ¬ Recovers inc region τ L q e H

def successes (inc : X → Finset E) (D : Finset (Finset X)) (M : ℕ) (δ : ℝ) :
    Finset (Finset E) :=
  univ.filter fun H => represents D M δ (solutions inc H)

/-- The finite dictionary obstruction. The exception term for graph
regularity is charged once, independent of dictionary cardinality. -/
theorem dictionary_count (inc : X → Finset E) (region : Finset E → Finset E)
    (D : Finset (Finset X)) {M : ℕ} {τ π δ : ℝ}
    (ht : 0 ≤ τ) (hp : 0 ≤ π) (hd : 0 ≤ δ)
    (hM : (M : ℝ) * (τ + π * (1+δ)) < 1-δ)
    (hv : 4 * Fintype.card E ≤ (v+1) * (L+1))
    (hs : ∀ H, (solutions inc H).Nonempty) (q e : ℕ) :
    π^v * ((successes inc D M δ).card : ℝ) ≤
      π^v * ((exceptional inc region τ L q e).card : ℝ) +
        D.card * (2 * (possibilities (Fintype.card E) q e : ℝ)) := by
  let I := fun W => (univ : Finset (Finset E)).filter fun H =>
    Recovers inc region τ L q e H ∧ Useful τ π (solutions inc H) W
  have hsub : successes inc D M δ ⊆ exceptional inc region τ L q e ∪ D.biUnion I := by
    intro H hh
    by_cases hr : Recovers inc region τ L q e H
    · obtain ⟨W, hw, hu⟩ := useful_member ht hp hd hM (hs H) (mem_filter.mp hh).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨W, hw, mem_filter.mpr ⟨mem_univ _,hr,hu⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hr⟩)
  have hsum : ((successes inc D M δ).card : ℝ) ≤
      ((exceptional inc region τ L q e).card : ℝ) + ∑ W ∈ D, ((I W).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ π^v)).trans
  rw [mul_add, mul_sum]
  apply add_le_add_right
  calc
    _ ≤ ∑ _W ∈ D, 2 * (possibilities (Fintype.card E) q e : ℝ) := by
      apply sum_le_sum
      intro W _
      exact single_count hp hv W (I W) (fun _ hh => (mem_filter.mp hh).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-! ## Exact exponential cost of inaccuracies -/

def entropy (z : ℝ) : ℝ := -z * Real.logb 2 z - (1-z) * Real.logb 2 (1-z)

/-- Counting the Hamming ball in bits without a polynomial prefactor. -/
theorem volume_entropy {N : ℕ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2)
    (he : (e : ℝ) ≤ z * N) :
    (volume N e : ℝ) ≤ (2 : ℝ)^(entropy z * N) := by
  let t := z / (1-z)
  have hz1 : 0 < 1-z := by linarith
  have ht : 0 < t := div_pos hz hz1
  have ht' : t ≤ 1 := (div_le_iff₀ hz1).mpr (by linarith)
  have he' : e ≤ N := by
    have h : (e : ℝ) ≤ N := he.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact_mod_cast h
  have hbase : (0 : ℝ) < 2 := by norm_num
  have htwo : (2 : ℝ) ≠ 1 := by norm_num
  have hid : entropy z * N = Real.logb 2 (t+1) * N - Real.logb 2 t * (z*N) := by
    have ht1 : t+1 = 1/(1-z) := by unfold t; field_simp; ring
    rw [ht1, Real.logb_div one_ne_zero hz1.ne', Real.logb_one, entropy]
    unfold t
    rw [Real.logb_div hz.ne' hz1.ne']
    ring
  rw [hid, Real.rpow_sub hbase, Real.rpow_mul_natCast hbase.le,
    Real.rpow_logb hbase htwo (by positivity), Real.rpow_mul hbase.le,
    Real.rpow_logb hbase htwo ht, le_div_iff₀ (by positivity)]
  apply le_trans _ (volume_weighted he' ht.le ht')
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' he

omit [DecidableEq E] in
def prob (I : Finset (Finset E)) : ℝ := (I.card : ℝ) / (2 : ℝ)^(Fintype.card E)

omit [DecidableEq E] in
theorem prob_univ : prob (univ : Finset (Finset E)) = 1 := by
  rw [prob, card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

theorem dictionary_prob (inc : X → Finset E) (region : Finset E → Finset E)
    (D : Finset (Finset X)) {M : ℕ} {τ π δ : ℝ}
    (ht : 0 ≤ τ) (hp : 0 < π) (hd : 0 ≤ δ)
    (hM : (M : ℝ) * (τ + π * (1+δ)) < 1-δ)
    (hv : 4 * Fintype.card E ≤ (v+1) * (L+1))
    (hs : ∀ H, (solutions inc H).Nonempty) (hq : q ≤ Fintype.card E) (e : ℕ) :
    prob (successes inc D M δ) ≤ prob (exceptional inc region τ L q e) +
      D.card * (2 * (volume (Fintype.card E) e : ℝ)) / ((2 : ℝ)^q * π^v) := by
  have h := dictionary_count inc region D ht hp.le hd hM hv hs q e
  have hspl : (2 : ℝ)^Fintype.card E =
      2^(Fintype.card E - q) * 2^q := by rw [← pow_add, Nat.sub_add_cancel hq]
  rw [possibilities, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  unfold prob
  rw [← mul_div_mul_left _ _ (pow_pos hp v).ne']
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  rw [hspl]
  exact le_of_eq (by field_simp)

/-- A gap of g bits beyond the dictionary size, error description length,
and cost of conditioning v successful probes yields a factor of 2^(-g). -/
theorem dictionary_gap (inc : X → Finset E) (region : Finset E → Finset E)
    (D : Finset (Finset X)) {M : ℕ} {τ π δ z B b g : ℝ}
    (ht : 0 ≤ τ) (hp : 0 < π) (hd : 0 ≤ δ)
    (hM : (M : ℝ) * (τ + π * (1+δ)) < 1-δ)
    (hv : 4 * Fintype.card E ≤ (v+1) * (L+1))
    (hs : ∀ H, (solutions inc H).Nonempty) (hq : q ≤ Fintype.card E)
    (hz : 0 < z) (hz' : z ≤ 1/2) (he : (e : ℝ) ≤ z * Fintype.card E)
    (hD : (D.card : ℝ) ≤ (2 : ℝ)^B) (hb : (2 : ℝ)^(-b) ≤ π^v)
    (gap : B + 1 + entropy z * Fintype.card E + b + g ≤ q) :
    prob (successes inc D M δ) ≤ prob (exceptional inc region τ L q e) + (2 : ℝ)^(-g) := by
  apply (dictionary_prob inc region D ht hp hd hM hv hs hq e).trans
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  have he' := volume_entropy hz hz' he
  calc
    _ ≤ (2 : ℝ)^B * (2 * (2 : ℝ)^(entropy z * Fintype.card E)) := by gcongr
    _ ≤ (2 : ℝ)^(-g) * ((2 : ℝ)^q * (2 : ℝ)^(-b)) := by
      have h : (0 : ℝ) < 2 := by norm_num
      have hscale : (2 : ℝ) * (2 : ℝ)^(entropy z * Fintype.card E) =
          (2 : ℝ)^(1 + entropy z * Fintype.card E) := by
        rw [Real.rpow_add h, Real.rpow_one]
      rw [hscale, ← Real.rpow_natCast, ← Real.rpow_add h, ← Real.rpow_add h,
        ← Real.rpow_add h]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ _ := by gcongr

end
end Typical
