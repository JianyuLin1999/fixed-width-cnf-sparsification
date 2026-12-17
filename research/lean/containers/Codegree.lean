import Containers

/-!
# Weighted codegree containers of arbitrary rank

The input interface consists only of the inexpensive remainder and the
refined fingerprint estimate at bounded rank. Truncation and all weighted
incidence estimates are proved below.
-/

namespace Flagship.Containers
open Finset
noncomputable section

/-- The bounded-rank input supplied by the partition construction. -/
def CheapInput (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ H : Graph V, ∀ (r : ℕ) (q β : ℝ), 2 ≤ r → 0 < q → q < 1/256 →
    0 < β → β ≤ 1/(8*(r:ℝ)) → (∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) →
    ∃ R : Plan V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ R.container S ∧
      ((S.card:ℝ) ≤ 256*q*(((R.container S \ S).card:ℝ) +
        ((Fintype.card V:ℝ) - (R.container S).card)/β)) ∧
      (∀ E ∈ H, E ⊆ R.container S → ∃ F ∈ R.remainder S, F ⊆ E) ∧
      (∀ F ∈ R.remainder S, 2 ≤ F.card) ∧
      (∑ F ∈ R.remainder S, q^F.card) ≤ β*q*((R.container S \ S).card:ℝ)/2

/-- The improved bounded-rank estimate retains the full container term. -/
def SharpInput (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ H : Graph V, ∀ (r : ℕ) (q β : ℝ), 2 ≤ r → 0 < q → q < 1/256 →
    0 < β → β ≤ 1/(8*(r:ℝ)) → (∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) →
    ∃ R : Plan V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ R.container S ∧
      ((S.card:ℝ) ≤ 128*q*(((R.container S).card:ℝ) +
        ((Fintype.card V:ℝ) - (R.container S).card)/β)) ∧
      (∀ E ∈ H, E ⊆ R.container S → ∃ F ∈ R.remainder S, F ⊆ E) ∧
      (∀ F ∈ R.remainder S, 2 ≤ F.card) ∧
      (∑ F ∈ R.remainder S, q^F.card) ≤ β*q*((R.container S \ S).card:ℝ)/2

variable {V : Type*} [DecidableEq V] {H : Graph V} {w : Finset V → ℝ}

/-- Weighted codegree of a specified vertex set. -/
def codegree (H : Graph V) (w : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ E ∈ H, if A ⊆ E then w E else 0

/-- A weighted union bound. The indexing set may consist of vertices or
of entire edges of the inexpensive remainder. -/
theorem weighted_cover_le {J : Graph V} (hw : ∀ E ∈ H, 0 ≤ w E) (hJ : J ⊆ H)
    {α : Type*} (T : Finset α) (A : α → Finset V)
    (hc : ∀ E ∈ J, ∃ i ∈ T, A i ⊆ E) :
    ∑ E ∈ J, w E ≤ ∑ i ∈ T, codegree H w (A i) := by
  have hpos : ∀ E ∈ H, ∀ i ∈ T, (0 : ℝ) ≤ if A i ⊆ E then w E else 0 := by
    intro E he i _
    split
    · exact hw E he
    · exact le_rfl
  unfold codegree
  rw [Finset.sum_comm (s := T)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hJ
    (fun E he _ => Finset.sum_nonneg (hpos E he)))
  refine Finset.sum_le_sum (fun E he => ?_)
  obtain ⟨i,hi,hiE⟩ := hc E he
  simpa only [if_pos hiE] using Finset.single_le_sum (hpos E (hJ he)) hi

variable [Fintype V] {q δ d β : ℝ}

/-- Double-counting incidences works for arbitrary weights. -/
theorem codegree_incidence (H : Graph V) (w : Finset V → ℝ) :
    ∑ E ∈ H, (E.card : ℝ) * w E = ∑ v : V, codegree H w {v} := by
  unfold codegree
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl (fun E _ => ?_)
  simp only [Finset.singleton_subset_iff, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

omit [Fintype V] in
private theorem single_bound
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d)
    (v : V) : codegree H w {v} ≤ d := by
  simpa using hdeg {v} (Finset.singleton_nonempty _)

private theorem incidence_le
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d) :
    ∑ E ∈ H, (E.card : ℝ) * w E ≤ (Fintype.card V : ℝ) * d := by
  rw [codegree_incidence]
  refine (Finset.sum_le_sum (fun v _ => single_bound hdeg v)).trans ?_
  simp

private theorem delta_control (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card-1) * (∑ E ∈ H, w E) / Fintype.card V) :
    δ ≤ 1 ∧ ∃ d : ℝ, 0 < d ∧ (∑ E ∈ H, w E) = δ * Fintype.card V * d ∧
      ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d := by
  obtain ⟨E,heE⟩ := Finset.nonempty_of_sum_ne_zero he.ne'
  have hn : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr ((Finset.card_pos.mpr (hH E heE)).trans_le (Finset.card_le_univ E))
  let d := (∑ E ∈ H, w E) / (δ * Fintype.card V)
  have hp : 0 < d := div_pos he (mul_pos hd hn)
  have hid : (∑ E ∈ H, w E) = δ * Fintype.card V * d := by
    unfold d
    field_simp
  have hs : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d := by
    intro A hA
    refine (hdeg A hA).trans (le_of_eq ?_)
    unfold d
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  refine ⟨?_, d,hp,hid,hs⟩
  have hle : (∑ E ∈ H, w E) ≤ (Fintype.card V : ℝ) * d := by
    refine le_trans (Finset.sum_le_sum ?_) (incidence_le hs)
    intro F hf
    have hcard : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr (hH F hf)
    exact le_mul_of_one_le_left (hw F hf) hcard
  rw [hid, mul_assoc] at hle
  exact (mul_le_iff_le_one_left (mul_pos hn hp)).mp hle

/-- The same first-degree bound controls the total mass of edges that
meet the complement of a container. -/
private theorem crossing_bound (C : Finset V) (hw : ∀ E ∈ H, 0 ≤ w E)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d) :
    ∑ E ∈ H with ¬ E ⊆ C, w E ≤ ((Fintype.card V : ℝ) - C.card) * d := by
  refine (weighted_cover_le hw (Finset.filter_subset _ _) Cᶜ (fun v => {v}) ?_).trans ?_
  · intro E he
    obtain ⟨v,hv,hvc⟩ := Finset.not_subset.mp (Finset.mem_filter.mp he).2
    exact ⟨v,Finset.mem_compl.mpr hvc,Finset.singleton_subset_iff.mpr hv⟩
  · refine (Finset.sum_le_sum (fun v _ => single_bound hdeg v)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]

/-- Every omitted edge has size larger than 1 / (8 * β), so its weight is
at most 8 * β times its contribution to the incidence sum. -/
private theorem tail_bound {J : Graph V} (hw : ∀ E ∈ H, 0 ≤ w E) (hb : 0 < β)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d)
    (hJ : J ⊆ H) (ht : ∀ E ∈ J, ¬ E.card ≤ ⌊1 / (8 * β)⌋₊) :
    ∑ E ∈ J, w E ≤ 8 * β * Fintype.card V * d := by
  calc
    _ ≤ ∑ E ∈ J, (8 * β) * ((E.card : ℝ) * w E) := by
      refine Finset.sum_le_sum (fun E he => ?_)
      have hlarge : 1 / (8 * β) < (E.card : ℝ) := lt_of_not_ge (fun h => ht E he (Nat.le_floor h))
      have h1 : 1 ≤ 8 * β * (E.card : ℝ) := by
        linarith [(div_lt_iff₀ (by positivity : 0 < 8 * β)).mp hlarge]
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hw E (hJ he)) h1
    _ ≤ 8 * β * ((Fintype.card V : ℝ) * d) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hJ
        (fun E he _ => mul_nonneg (Nat.cast_nonneg _) (hw E he))).trans (incidence_le hdeg)
    _ = _ := by ring

/-- The cheap cover controls the mass of the surviving low-rank edges. -/
private theorem low_rank_bound {J G : Graph V} (hw : ∀ E ∈ H, 0 ≤ w E) (hJ : J ⊆ H)
    (hq : 0 < q) (hp : 0 < d)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d)
    (hc : ∀ E ∈ J, ∃ F ∈ G, F ⊆ E)
    (hg : ∀ F ∈ G, 2 ≤ F.card)
    (hs : ∑ F ∈ G, q^F.card ≤ β * q * Fintype.card V / 2) :
    ∑ E ∈ J, w E ≤ β * Fintype.card V * d / 2 := by
  calc
    _ ≤ ∑ F ∈ G, codegree H w F := weighted_cover_le hw hJ G id hc
    _ ≤ ∑ F ∈ G, q^F.card * (d/q) := by
      refine Finset.sum_le_sum (fun F hf => ?_)
      have hf' : 1 ≤ F.card := le_trans (by norm_num) (hg F hf)
      refine (hdeg F (Finset.card_pos.mp hf')).trans (le_of_eq ?_)
      have hid : q^(F.card-1) * q = q^F.card := by rw [← pow_succ, Nat.sub_add_cancel hf']
      rw [← hid]
      field_simp
    _ ≤ (β * q * Fintype.card V / 2) * (d/q) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (div_pos hp hq).le
    _ = _ := by field_simp

/-- The induced mass estimate is against the original hypergraph, including
edges longer than the chosen rank cutoff. -/
private theorem induced_bound {C : Finset V} {G : Graph V}
    (hw : ∀ E ∈ H, 0 ≤ w E) (hb : 0 < β) (hq : 0 < q) (hp : 0 < d)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d)
    (hc : ∀ E ∈ H.filter (fun E => E.card ≤ ⌊1 / (8 * β)⌋₊), E ⊆ C → ∃ F ∈ G, F ⊆ E)
    (hg : ∀ F ∈ G, 2 ≤ F.card)
    (hs : ∑ F ∈ G, q^F.card ≤ β * q * Fintype.card V / 2) :
    ∑ E ∈ H with E ⊆ C, w E ≤ 17/2 * (β * Fintype.card V * d) := by
  let J := H.filter (fun E => E ⊆ C)
  let P := fun E : Finset V => E.card ≤ ⌊1 / (8 * β)⌋₊
  have hJ : J ⊆ H := Finset.filter_subset _ _
  have hsmall : ∀ E ∈ J.filter P, ∃ F ∈ G, F ⊆ E := by
    intro E he
    obtain ⟨he,hsize⟩ := Finset.mem_filter.mp he
    obtain ⟨hmem,hsub⟩ := Finset.mem_filter.mp he
    exact hc E (Finset.mem_filter.mpr ⟨hmem,hsize⟩) hsub
  have hs' := low_rank_bound hw ((Finset.filter_subset P J).trans hJ) hq hp hdeg hsmall hg hs
  have ht := tail_bound hw hb hdeg ((Finset.filter_subset (fun E => ¬ P E) J).trans hJ)
    (fun E he => (Finset.mem_filter.mp he).2)
  change ∑ E ∈ J, w E ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not J P w]
  linarith

/-- Truncate at the largest integer rank allowed by the parameter β. -/
private theorem rank_choice (hb : 0 < β) (hb' : β ≤ 1/16) :
    2 ≤ ⌊1 / (8 * β)⌋₊ ∧ β ≤ 1 / (8 * (⌊1 / (8 * β)⌋₊ : ℝ)) := by
  have hr : 2 ≤ ⌊1 / (8 * β)⌋₊ :=
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by norm_num; linarith))
  have hr' : 0 < (⌊1 / (8 * β)⌋₊ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hr)
  have hle := Nat.floor_le (by positivity : 0 ≤ 1 / (8 * β))
  refine ⟨hr,(le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith [(le_div_iff₀ (by positivity : 0 < 8 * β)).mp hle]

private theorem deficit_from_mass {C : Finset V} (hw : ∀ E ∈ H, 0 ≤ w E)
    (hp : 0 < d) (hid : (∑ E ∈ H, w E) = δ * Fintype.card V * d)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤ q^(A.card-1) * d)
    (hm : ∑ E ∈ H with E ⊆ C, w E ≤ 1/2 * (∑ E ∈ H, w E)) :
    δ * Fintype.card V / 2 ≤ (Fintype.card V : ℝ) - C.card := by
  have hcross := crossing_bound C hw hdeg
  have hsum := Finset.sum_filter_add_sum_filter_not H (fun E => E ⊆ C) w
  apply le_of_mul_le_mul_right _ hp
  linarith

/-- Convert the two fingerprint terms to a single multiple of the
container deficit. The coefficient is 256 · 2 + 256 · 32 = 512 · 17. -/
private theorem fingerprint_bound {n c t s : ℝ}
    (hd : 0 < δ) (hq : 0 < q) (hn : 0 ≤ n) (ht : t ≤ n)
    (hD : δ * n / 2 ≤ n - c)
    (hsize : s ≤ 256*q*(t + (n - c)/(δ/32))) :
    c ≤ n - max (δ*n/2) (δ*(s - q*n)/(2^9*17*q)) := by
  have h1 : δ * s ≤ 256 * q * (δ * n + 32 * (n-c)) := by
    calc
      _ ≤ δ * (256*q*(n+(n-c)/(δ/32))) :=
        mul_le_mul_of_nonneg_left
          (hsize.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))) hd.le
      _ = _ := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hD hq.le
  refine le_sub_comm.mpr (max_le hD ?_)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [mul_nonneg hd.le (mul_nonneg hq.le hn)]

/-- Weighted arbitrary-rank containers. The bound on the induced mass
holds for the full input. The cheap remainder itself need only cover
the truncation, which is why it is absent from this conclusion. -/
theorem weighted_codegree_strong (input : CheapInput V) (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ C : Finset V → Finset V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ C S ∧
      (∑ E ∈ H with E ⊆ C S, w E) ≤ 17/64 * (∑ E ∈ H, w E) ∧
      ((C S).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * ((S.card : ℝ) - q * Fintype.card V) / (2^9*17*q)) := by
  obtain ⟨hd1,d,hp,hid,hcodeg⟩ := delta_control hH hw he hd hdeg
  let r := ⌊1 / (8 * (δ/32))⌋₊
  obtain ⟨hr,hb⟩ := rank_choice (by positivity : 0 < δ/32) (by linarith)
  let K := H.filter fun E => E.card ≤ r
  have hK : ∀ E ∈ K, E.Nonempty ∧ E.card ≤ r :=
    fun E he => ⟨hH E (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  obtain ⟨R,hR⟩ := input K r q (δ/32) hr hq hq' (by positivity) hb hK
  refine ⟨R.container, ?_⟩
  intro I hi
  have hI : Legal K I := fun E he => hi E (Finset.mem_filter.mp he).1
  obtain ⟨S,hSI,hIC,hsize,hcov,hg,hs⟩ := hR I hI
  have ht : ((R.container S \ S).card : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have hraw := induced_bound hw (by positivity : 0 < δ/32) hq hp hcodeg hcov hg
    (hs.trans (by gcongr))
  have hm : ∑ E ∈ H with E ⊆ R.container S, w E ≤ 17/64 * (∑ E ∈ H, w E) := by
    rw [hid]
    linarith
  have hD := deficit_from_mass hw hp hid hcodeg (C := R.container S) (by linarith)
  exact ⟨S,hSI,hIC,hm,fingerprint_bound hd hq (by positivity) ht hD hsize⟩

/-- The codegree corollary with κ = 17, for all 0 < q < 1/256. -/
theorem weighted_codegree (input : CheapInput V) (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ C : Finset V → Finset V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ C S ∧
      ((C S).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * ((S.card : ℝ) - q * Fintype.card V) / (2^9*17*q)) := by
  obtain ⟨C,hC⟩ := weighted_codegree_strong input H w hH hw he hd hq hq' hdeg
  refine ⟨C, ?_⟩
  intro I hi
  obtain ⟨S,hSI,hIC,_,hsize⟩ := hC I hi
  exact ⟨S,hSI,hIC,hsize⟩

/-- Both maps in the original parameter range. The fingerprint map is
defined on every vertex subset, with guarantees on independent sets. -/
theorem weighted_codegree_maps (input : CheapInput V) (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < δ/(2^9*17))
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ S C : Finset V → Finset V, ∀ I, Legal H I → S I ⊆ I ∧ I ⊆ C (S I) ∧
      ((C (S I)).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * (((S I).card : ℝ) - q * Fintype.card V) / (2^9*17*q)) := by
  have hd1 := (delta_control hH hw he hd hdeg).1
  have hq'' : q < 1/256 := by linarith
  obtain ⟨C,hC⟩ := weighted_codegree input H w hH hw he hd hq hq'' hdeg
  choose! S hS using hC
  exact ⟨S,C,hS⟩

/-- The improved estimate uses 128 instead of 256. With β = δ/17
the coefficient becomes 128 · (2 + 17) = 512 · (19 / 4). -/
private theorem sharp_fingerprint_bound {n c s : ℝ}
    (hd : 0 < δ) (hq : 0 < q) (hn : 0 ≤ n) (ht : c ≤ n)
    (hD : δ * n / 2 ≤ n - c)
    (hsize : s ≤ 128*q*(c + (n - c)/(δ/17))) :
    c ≤ n - max (δ*n/2) (δ*(s - q*n)/(2^9*(19/4)*q)) := by
  have h1 : δ * s ≤ 128 * q * (δ * n + 17 * (n-c)) := by
    calc
      _ ≤ δ * (128*q*(n+(n-c)/(δ/17))) :=
        mul_le_mul_of_nonneg_left
          (hsize.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))) hd.le
      _ = _ := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hD hq.le
  refine le_sub_comm.mpr (max_le hD ?_)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [mul_nonneg hd.le (mul_nonneg hq.le hn)]

/-- At β = δ/17 the tail costs at most 8/17 of the original mass
and the remaining induced edges cost at most 1/34. Their sum is 1/2. -/
theorem weighted_codegree_sharp (input : SharpInput V) (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ C : Finset V → Finset V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ C S ∧
      (∑ E ∈ H with E ⊆ C S, w E) ≤ 1/2 * (∑ E ∈ H, w E) ∧
      ((C S).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * ((S.card : ℝ) - q * Fintype.card V) / (2^9*(19/4)*q)) := by
  obtain ⟨hd1,d,hp,hid,hcodeg⟩ := delta_control hH hw he hd hdeg
  let r := ⌊1 / (8 * (δ/17))⌋₊
  obtain ⟨hr,hb⟩ := rank_choice (by positivity : 0 < δ/17) (by linarith)
  let K := H.filter fun E => E.card ≤ r
  have hK : ∀ E ∈ K, E.Nonempty ∧ E.card ≤ r :=
    fun E he => ⟨hH E (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  obtain ⟨R,hR⟩ := input K r q (δ/17) hr hq hq' (by positivity) hb hK
  refine ⟨R.container, ?_⟩
  intro I hi
  have hI : Legal K I := fun E he => hi E (Finset.mem_filter.mp he).1
  obtain ⟨S,hSI,hIC,hsize,hcov,hg,hs⟩ := hR I hI
  have ht : ((R.container S \ S).card : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have hraw := induced_bound hw (by positivity : 0 < δ/17) hq hp hcodeg hcov hg
    (hs.trans (by gcongr))
  have hm : ∑ E ∈ H with E ⊆ R.container S, w E ≤ 1/2 * (∑ E ∈ H, w E) := by
    rw [hid]
    linarith
  have hD := deficit_from_mass hw hp hid hcodeg hm
  exact ⟨S,hSI,hIC,hm,sharp_fingerprint_bound hd hq (by positivity)
    (Nat.cast_le.mpr (Finset.card_le_univ _)) hD hsize⟩

/-- The two maps with κ = 19/4 in the original parameter range. -/
theorem weighted_codegree_sharp_maps (input : SharpInput V) (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < δ/(2^9*(19/4)))
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ S C : Finset V → Finset V, ∀ I, Legal H I → S I ⊆ I ∧ I ⊆ C (S I) ∧
      ((C (S I)).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * (((S I).card : ℝ) - q * Fintype.card V) / (2^9*(19/4)*q)) := by
  have hd1 := (delta_control hH hw he hd hdeg).1
  have hq'' : q < 1/256 := by linarith
  obtain ⟨C,hC⟩ := weighted_codegree_sharp input H w hH hw he hd hq hq'' hdeg
  choose! S hS using hC
  exact ⟨S,C,fun I hi => ⟨(hS I hi).1,(hS I hi).2.1,(hS I hi).2.2.2⟩⟩

end
end Flagship.Containers
