import QuadBudget

/-!
# An exterior bound on a full cube of arbitrary dimension
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

namespace FaceRows

/-- For a fixed outside label some corner has joint omission weight
at most the excess of the price over the dimension. Only active rows
of the cube are counted. No restriction on opposite marks is needed. -/
theorem exterior_bound (d : FaceRows f Q K n) (a : Family W w f T)
    (k : I) (_hk : k ∉ Q) :
    ∃ i ∈ Q, mass w ((living W f Q).filter fun v => i ∈ omissions f Q v ∧
      v ∉ f k) + n ≤ left W w f T Q := by
  let E := K.filter fun A => through W f Q A k ∧ ¬ through W f Q (Q \ A) k
  have he (A) (ha : A ∈ E) : Q \ A ∉ E :=
    fun h => (mem_filter.mp ha).2.2 (mem_filter.mp h).2.1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (cubeFace Q E).card by
    rw [(d.face (E:=E) (filter_subset _ _) he).2]
    exact pow_pos (by decide) _)
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  let F := K.filter fun A => i ∈ A
  have hf (A) (ha : A ∈ F) : Q \ A ∉ F :=
    fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (mem_filter.mp ha).2
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cubeFace Q F).card by
    rw [(d.face (E:=F) (filter_subset _ _) hf).2]
    exact pow_pos (by decide) _)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  let U := (living W f Q).filter fun v => i ∈ omissions f Q v ∧ v ∉ f k
  have side (A) (ha : A ∈ K) (h : i ∈ A) : A ∈ octAway K p :=
    mem_filter.mpr ⟨ha,hp' _ (mem_filter.mpr ⟨ha,h⟩)⟩
  have hit (v) (hv : v ∈ U) : p ∉ omissions f Q v := by
    obtain ⟨hv,hi₁,_⟩ := mem_filter.mp hv
    by_cases h : omissions f Q v ∈ K
    · exact (mem_filter.mp (side _ h hi₁)).2
    obtain ⟨A,ha,_,_,_,ha',_⟩ := d.containers (mem_filter.mp hv).2 h
    exact fun ht => (mem_filter.mp (side _ ha (ha' hi₁))).2 (ha' ht)
  refine ⟨i,hi,d.spare a hp (U:=U) ?_ ?_⟩
  · intro v hv
    exact mem_sdiff.mpr ⟨by_contra fun h => hit v hv (mem_omissions.mpr ⟨hp,h⟩),
      fun h => (mem_omissions.mp (mem_filter.mp hv).2.1).2 (core_in hi h)⟩
  intro A ha j hj
  have hpa : p ∈ Q \ A := mem_sdiff.mpr ⟨hp,(mem_filter.mp ha).2⟩
  have hja : j ∈ Q \ (Q \ A) :=
    mem_sdiff.mpr ⟨hj.mem,fun h => (mem_sdiff.mp h).2 hj.hit⟩
  by_cases hb : through W f Q (Q \ A) k
  · refine (a.blocked hb hja).trans (a.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_in hpa (mem_sdiff.mp hv).1,hv'⟩,
      fun h => (mem_filter.mp h).2.2 hw⟩
  refine (a.charge (d.rows _ (d.closed A (mem_filter.mp ha).1)) hj.mem (mem_sdiff.mp hja).2).trans
    (a.mono ?_)
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_in hpa hv,hv'⟩,fun h => ?_⟩
  obtain ⟨hv,hi₁,hw⟩ := mem_filter.mp h
  have ht : j ∈ omissions f Q v := mem_omissions.mpr ⟨hj.mem,hv'⟩
  by_cases hm : omissions f Q v ∈ K
  · have hm' := hj.uniq _ (side _ hm hi₁) ht
    apply hi' _ (show omissions f Q v ∈ E from
      mem_filter.mpr ⟨hm,⟨v,hv,rfl,hw⟩,hm'.symm ▸ hb⟩) hi₁
  obtain ⟨B,hb,C,hc,hne,hb',hc'⟩ := d.containers (mem_filter.mp hv).2 hm
  exact hne ((hj.uniq B (side _ hb (hb' hi₁)) (hb' ht)).trans
    (hj.uniq C (side _ hc (hc' hi₁)) (hc' ht)).symm)

/-- A sufficiently light disjoint pool must cover the entire cube
together with each additional label outside both sets. -/
theorem force_extension (d : FaceRows f Q K n) (a : Family W w f T)
    (hp : RowAt f J P) (hs : Q ⊆ J \ P) (hk : k ∈ J \ (P ∪ Q))
    (hx : left W w f T Q + extra W w f J P < n + 2) :
    ∃ R, RowAt f J R ∧ Disjoint P R ∧ Q ⊆ R ∧ k ∈ R := by
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  obtain ⟨i,hi,hy⟩ := d.exterior_bound a k (fun h => hk' (mem_union_right _ h))
  obtain ⟨hiJ,hiP⟩ := mem_sdiff.mp (hs hi)
  let D := pool W f J P
  have h₁ : 1 ≤ mass w (D \ f i) := by
    unfold D
    rw [pool_charge hiJ]
    exact a.charge hp hiJ hiP
  have h₂ : 1 ≤ mass w (D \ f k) := by
    unfold D
    rw [pool_charge hk]
    exact a.charge hp hk (fun h => hk' (mem_union_left _ h))
  by_contra! h
  have h₃ := a.mono (show (D \ f i) ∩ (D \ f k) ⊆
      (living W f Q).filter (fun v => i ∈ omissions f Q v ∧ v ∉ f k) from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨hD,hi'⟩ := mem_sdiff.mp hv
    have hh := (mem_sdiff.mp hv').2
    obtain ⟨hr,hd⟩ := hp.neighbor hD
    have hi₀ : i ∈ omissions f Q v := mem_omissions.mpr ⟨hi,hi'⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hD).1).1,
      ⟨⟨filter_subset _ _,?_⟩,⟨i,hi₀⟩,v,rfl⟩⟩,hi₀,hh⟩
    intro hs'
    refine h _ hr hd ?_ (mem_omissions.mpr ⟨hk,hh⟩)
    exact fun j hj => mem_omissions.mpr ⟨(mem_sdiff.mp (hs hj)).1,
      (mem_omissions.mp (hs' hj)).2⟩)
  have h₄ : mass w ((D \ f i) ∪ (D \ f k)) ≤ extra W w f J P :=
    a.mono (show (D \ f i) ∪ (D \ f k) ⊆ D from union_subset sdiff_subset sdiff_subset)
  have hu : mass w ((D \ f i) ∪ (D \ f k)) + mass w ((D \ f i) ∩ (D \ f k)) =
      mass w (D \ f i) + mass w (D \ f k) := sum_union_inter
  linarith only [hx,hy,h₁,h₂,h₃,h₄,hu]

end FaceRows

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
