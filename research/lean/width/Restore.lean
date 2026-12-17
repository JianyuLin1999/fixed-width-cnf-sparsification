import Mathlib

/-!
Two-coordinate density restoration for a finite product.

The letters and the coordinate type are arbitrary finite types. An accepted word
is kept as a full function, also after some coordinates have been fixed. The
cardinality of a section is normalized by the number of assignments to *unfixed*
coordinates. This permits direct use of the original acceptance predicate.
-/

noncomputable section

namespace Flagship.Restore

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- Words of W agreeing with x on every coordinate in S. -/
def fiber (W : Finset (ι → α)) (S : Finset ι) (x : ι → α) : Finset (ι → α) :=
  W.filter fun y => ∀ i ∈ S, y i = x i

omit [DecidableEq ι] in
@[simp] theorem mem_fiber {W : Finset (ι → α)} {S : Finset ι} {x y : ι → α} :
    y ∈ fiber W S x ↔ y ∈ W ∧ ∀ i ∈ S, y i = x i := by
  simp [fiber]

omit [DecidableEq ι] in
@[simp] theorem fiber_empty (W : Finset (ι → α)) (x : ι → α) :
    fiber W ∅ x = W := by
  ext y
  simp

/-- A representative in a nested section records all the values fixed so far. -/
theorem fiber_union {W : Finset (ι → α)} {S A : Finset ι} {x y z : ι → α}
    (hz : z ∈ fiber (fiber W S x) A y) :
    fiber W (S ∪ A) z = fiber (fiber W S x) A y := by
  obtain ⟨⟨_, hzs⟩, hza⟩ := (show (z ∈ W ∧ ∀ i ∈ S, z i = x i) ∧
      ∀ i ∈ A, z i = y i by simpa only [mem_fiber] using hz)
  ext w
  simp only [mem_fiber]
  constructor
  · rintro ⟨hw, he⟩
    refine ⟨⟨hw, ?_⟩, ?_⟩
    · exact fun i hi => (he i (Finset.mem_union_left _ hi)).trans (hzs i hi)
    · exact fun i hi => (he i (Finset.mem_union_right _ hi)).trans (hza i hi)
  · rintro ⟨⟨hw, hs⟩, ha⟩
    refine ⟨hw, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · exact (hs i h).trans (hzs i h).symm
    · exact (ha i h).trans (hza i h).symm

/-- Probability of the atom y on A for a uniform member of V. -/
def atomMass (V : Finset (ι → α)) (A : Finset ι) (y : ι → α) : ℝ :=
  ((fiber V A y).card : ℝ) / V.card

variable [Fintype α]

/-- All one- and two-coordinate marginals on slots outside S have bounded density. -/
def Flat (V : Finset (ι → α)) (S : Finset ι) (D : ℝ) : Prop :=
  ∀ A : Finset ι, Disjoint S A → 1 ≤ A.card → A.card ≤ 2 →
    ∀ y : ι → α, atomMass V A y ≤ D / (Fintype.card α : ℝ) ^ A.card

/-- A certificate of t successive heavy-atom restrictions, each fixing one or two
previously unfixed coordinates. The final representative belongs to the section. -/
inductive Trace (W : Finset (ι → α)) (D : ℝ) :
    ℕ → Finset ι → (ι → α) → Prop where
  | start (x : ι → α) (hx : x ∈ W) : Trace W D 0 ∅ x
  | step {t : ℕ} {S A : Finset ι} {x y z : ι → α}
      (previous : Trace W D t S x) (fresh : Disjoint S A)
      (lo : 1 ≤ A.card) (hi : A.card ≤ 2)
      (heavy : D / (Fintype.card α : ℝ) ^ A.card < atomMass (fiber W S x) A y)
      (chosen : z ∈ fiber (fiber W S x) A y) :
      Trace W D (t+1) (S ∪ A) z

variable [Fintype ι]

/-- Density in the full product. -/
def density (W : Finset (ι → α)) : ℝ :=
  (W.card : ℝ) / (Fintype.card α : ℝ) ^ Fintype.card ι

/-- Conditional acceptance density after setting the coordinates S to x. -/
def sectionDensity (W : Finset (ι → α)) (S : Finset ι) (x : ι → α) : ℝ :=
  ((fiber W S x).card : ℝ) /
    (Fintype.card α : ℝ) ^ (Fintype.card ι - S.card)

omit [DecidableEq ι] in
@[simp] theorem sectionDensity_empty (W : Finset (ι → α)) (x : ι → α) :
    sectionDensity W ∅ x = density W := by
  simp [sectionDensity, density]

/-- Restriction to the unfixed coordinates is injective on the section. -/
theorem fiber_card_le (W : Finset (ι → α)) (S : Finset ι) (x : ι → α) :
    (fiber W S x).card ≤ Fintype.card α ^ (Fintype.card ι - S.card) := by
  let f : ↥(fiber W S x) → (↥(Sᶜ) → α) := fun w i => w.val i.val
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact ((mem_fiber.mp u.property).2 i hi).trans ((mem_fiber.mp v.property).2 i hi).symm
    · exact congrFun huv ⟨i, Finset.mem_compl.mpr hi⟩
  simpa only [Fintype.card_coe, Fintype.card_fun, Finset.card_compl]
    using Fintype.card_le_of_injective f hf

variable [Nonempty α]

theorem sectionDensity_le_one (W : Finset (ι → α)) (S : Finset ι) (x : ι → α) :
    sectionDensity W S x ≤ 1 := by
  have hr : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold sectionDensity
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast fiber_card_le W S x

/-- The multiplicative change in relative density comes from the new atom's mass,
not from the absolute size of the new section. -/
theorem density_step {W : Finset (ι → α)} {S A : Finset ι} {x y z : ι → α} {D : ℝ}
    (fresh : Disjoint S A)
    (heavy : D / (Fintype.card α : ℝ) ^ A.card < atomMass (fiber W S x) A y)
    (chosen : z ∈ fiber (fiber W S x) A y) :
    D * sectionDensity W S x < sectionDensity W (S ∪ A) z := by
  have hr : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hv : (0 : ℝ) < (fiber W S x).card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨z, (mem_fiber.mp chosen).1⟩)
  have he : Fintype.card ι - S.card = A.card + (Fintype.card ι - (S ∪ A).card) := by
    have hu := Finset.card_le_univ (S ∪ A)
    have hu' := Finset.card_union_of_disjoint fresh
    omega
  have h := (div_lt_div_iff₀ (pow_pos hr A.card) hv).mp heavy
  unfold sectionDensity
  rw [fiber_union chosen, he, pow_add, ← div_div, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (pow_pos hr _)).mpr h

/-- The number of fixed coordinates is between t and 2t. The section has not
lost its representative, and its relative density has grown by at least D^t. -/
theorem Trace.bounds {W : Finset (ι → α)} {D : ℝ} {t : ℕ} {S : Finset ι} {x : ι → α}
    (tr : Trace W D t S x) (hD : 0 < D) :
    t ≤ S.card ∧ S.card ≤ 2*t ∧ x ∈ fiber W S x ∧
      D^t * density W ≤ sectionDensity W S x := by
  induction tr with
  | start x hx => simp [hx]
  | @step t S A x y z _ fresh lo hi heavy chosen ih =>
    obtain ⟨h1, h2, _, hg⟩ := ih
    have hu := Finset.card_union_of_disjoint fresh
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rwa [fiber_union chosen]
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hg hD.le).trans
        (density_step fresh heavy chosen).le

/-- A finite path exists ending at a section with both kinds of marginal control. -/
theorem exists_terminal (W : Finset (ι → α)) (D : ℝ) (hD : 0 < D) (hW : W.Nonempty) :
    ∃ (t : ℕ) (S : Finset ι) (x : ι → α), Trace W D t S x ∧ Flat (fiber W S x) S D := by
  classical
  let P : ℕ → Prop := fun t => ∃ S x, Trace W D t S x
  have h0 : P 0 := by
    obtain ⟨x,hx⟩ := hW
    exact ⟨∅, x, Trace.start x hx⟩
  let t := Nat.findGreatest P (Fintype.card ι)
  have ht : P t := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨S, x, tr⟩ := ht
  refine ⟨t, S, x, tr, ?_⟩
  intro A fresh lo hi y
  by_contra! heavy
  have hatom : 0 < atomMass (fiber W S x) A y :=
    lt_trans (by positivity) heavy
  have hne : (fiber (fiber W S x) A y).Nonempty := by
    by_contra hem
    have hz := Finset.not_nonempty_iff_eq_empty.mp hem
    simp [atomMass, hz] at hatom
  obtain ⟨z,hz⟩ := hne
  have hn := Trace.step tr fresh lo hi heavy hz
  have hle := (hn.bounds hD).1.trans (Finset.card_le_univ _)
  have hbad : t+1 ≤ t := Nat.le_findGreatest hle (show P (t+1) from ⟨_, _, hn⟩)
  omega


/-- The real bound D from Section 5. -/
def factor (k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℝ) / 4)

/-- The acceptance threshold in equation (6), with M slots. -/
def cutoff (k M : ℕ) : ℝ := (2 : ℝ) ^ (-((k : ℝ) * M / 128))

theorem factor_pos (k : ℕ) : 0 < factor k := Real.rpow_pos_of_pos (by norm_num) _

theorem cutoff_pos (k M : ℕ) : 0 < cutoff k M := Real.rpow_pos_of_pos (by norm_num) _

theorem steps_lt {k M t : ℕ} {δ : ℝ} (hd : cutoff k M < δ)
    (h : factor k ^ t * δ ≤ 1) : 32*t < M := by
  by_contra! hM
  have ha : (M : ℝ) ≤ 32*(t : ℝ) := by exact_mod_cast hM
  have hb : 1 ≤ factor k ^ t * cutoff k M := by
    unfold factor cutoff
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.one_le_rpow (by norm_num)
    linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlt := mul_lt_mul_of_pos_left hd (pow_pos (factor_pos k) t)
  exact (not_lt_of_ge h) (hb.trans_lt hlt)

/-- The good slots are the free slots of the template. The fixed slots S
record the final atom. The density bound is with respect to the remaining
product, whereas the flatness assertion uses the uniform accepted section. -/
structure Restored (W : Finset (ι → α)) (good : Finset ι) (k t : ℕ)
    (S : Finset ι) (x : ι → α) : Prop where
  trace : Trace W (factor k) t S x
  steps : 32*t < Fintype.card ι
  fixed : 16*S.card < Fintype.card ι
  representative : x ∈ fiber W S x
  gain : factor k ^ t * density W ≤ sectionDensity W S x
  cap : sectionDensity W S x ≤ 1
  flat : Flat (fiber W S x) S (factor k)
  survives : ∃ i ∈ good, i ∉ S

/-- Two-coordinate restoration with the exact constants of the manuscript.
No hypothesis on the accepted set other than its relative size is needed. -/
theorem restore (W : Finset (ι → α)) (good : Finset ι) (k : ℕ)
    (hgood : Fintype.card ι ≤ 8 * good.card)
    (hmass : cutoff k (Fintype.card ι) < density W) :
    ∃ (t : ℕ) (S : Finset ι) (x : ι → α), Restored W good k t S x := by
  have hW : W.Nonempty := by
    by_contra hh
    have hzero := Finset.not_nonempty_iff_eq_empty.mp hh
    have hpos := (cutoff_pos _ _).trans hmass
    simp [density, hzero] at hpos
  obtain ⟨t, S, x, tr, flat⟩ := exists_terminal W (factor k) (factor_pos k) hW
  obtain ⟨_, hS, hx, hg⟩ := tr.bounds (factor_pos k)
  have hb := sectionDensity_le_one W S x
  have ht := steps_lt hmass (hg.trans hb)
  have hs : S.card < good.card := by omega
  exact ⟨t, S, x, tr, ht, by omega, hx, hg, hb, flat,
    Finset.exists_mem_notMem_of_card_lt_card hs⟩

section Marginals

omit [Fintype ι] [Nonempty α]

omit [DecidableEq ι] in
/-- Explicit pointwise bound on one slot. -/
theorem Flat.single {V : Finset (ι → α)} {S : Finset ι} {D : ℝ}
    (h : Flat V S D) {i : ι} (hi : i ∉ S) (a : α) :
    ((V.filter fun w => w i = a).card : ℝ) / V.card ≤ D / Fintype.card α := by
  have hd : Disjoint S {i} := by simpa using hi
  have he : fiber V {i} (fun _ => a) = V.filter (fun w => w i = a) := by
    ext w
    simp
  simpa only [atomMass, he, Finset.card_singleton, pow_one] using
    h {i} hd (by simp) (by simp) (fun _ => a)

/-- Explicit pointwise bound on an ordered pair of distinct remaining slots. -/
theorem Flat.pair {V : Finset (ι → α)} {S : Finset ι} {D : ℝ}
    (h : Flat V S D) {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (a b : α) :
    ((V.filter fun w => w i = a ∧ w j = b).card : ℝ) / V.card ≤
      D / (Fintype.card α : ℝ)^2 := by
  have hd : Disjoint S {i, j} := by simp [hi, hj]
  let y : ι → α := fun l => if l = i then a else b
  have he : fiber V {i, j} y = V.filter (fun w => w i = a ∧ w j = b) := by
    ext w
    simp [y, hij.symm]
  simpa only [atomMass, he, Finset.card_pair hij] using
    h {i, j} hd (by simp [hij]) (by simp [hij]) y


/-- The uniform average over a finite set. -/
def mean {X : Type*} (V : Finset X) (g : X → ℝ) : ℝ :=
  (∑ x ∈ V, g x) / V.card

theorem mean_le_of_atoms {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (V : Finset X) (f : X → Y) (D : ℝ)
    (h : ∀ a, ((V.filter fun x => f x = a).card : ℝ) / V.card ≤ D / Fintype.card Y)
    (g : Y → ℝ) (hg : ∀ a, 0 ≤ g a) :
    mean V (fun x => g (f x)) ≤ D * mean Finset.univ g := by
  have he : (∑ x ∈ V, g (f x)) =
      ∑ a : Y, ((V.filter fun x => f x = a).card : ℝ) * g a := by
    calc
      _ = ∑ a : Y, ∑ x ∈ V, if f x = a then g a else 0 := by
        rw [Finset.sum_comm]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        simp
  unfold mean
  rw [he, Finset.card_univ, Finset.sum_div]
  calc
    _ ≤ ∑ a : Y, (D / (Fintype.card Y : ℝ)) * g a := by
      apply Finset.sum_le_sum
      intro a _
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (h a) (hg a)
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [DecidableEq ι] in
/-- Integrated form of the one-slot bound for nonnegative tests. -/
theorem Flat.mean_single {V : Finset (ι → α)} {S : Finset ι} {D : ℝ}
    (h : Flat V S D) {i : ι} (hi : i ∉ S)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    mean V (fun w => g (w i)) ≤ D * mean Finset.univ g :=
  mean_le_of_atoms V (fun w => w i) D (h.single hi) g hg

/-- Integrated form for functions of a fixed ordered pair. No conditional
probability bound given a rare value of the first slot is needed. -/
theorem Flat.mean_pair {V : Finset (ι → α)} {S : Finset ι} {D : ℝ}
    (h : Flat V S D) {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j)
    (g : α × α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    mean V (fun w => g (w i, w j)) ≤ D * mean Finset.univ g := by
  apply mean_le_of_atoms V (fun w => (w i, w j)) D _ g hg
  rintro ⟨a, b⟩
  simpa [Fintype.card_prod, sq] using h.pair hi hj hij a b

end Marginals
end Flagship.Restore
