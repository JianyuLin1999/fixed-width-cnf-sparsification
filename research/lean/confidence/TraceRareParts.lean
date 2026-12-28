import TraceRarePrice

/-!
# Price reductions for nonempty traces
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q : Finset I} {i j : I} {r q m : ℕ}

/-- All labels whose omitted vertices are disjoint from those of the reference. -/
def emptyTrace (W : Finset V) (f : I → Finset V) (J : Finset I) (i : I) :=
  J.filter fun j => traceKey W f J i j = ∅

theorem rare_single_price (ho : ∀ i, Pure H W w T (f i)) (hp : P.card = 1) :
    left W w f T P = 0 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hp
  have he : core W f {i} = f i := by
    ext v
    simp only [mem_core,mem_singleton,forall_eq]
    exact and_iff_right_of_imp (fun h => (ho i).1 h)
  rw [left,he,mass,(ho i).2.1,sub_self]

/-- A class of size at least two with a nonempty trace is properly contained
in the omission row of any vertex of that trace. -/
theorem rare_trace_row (hw : ∀ v, 0 < w v) (hf : Injective f)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hp : P ∈ traceParts W f J i)
    (hn : P ≠ emptyTrace W f J i) (hb : 1 < P.card) :
    ∃ Q, RowAt f J Q ∧ i ∈ Q ∧ P ⊂ Q := by
  have hni : i ∉ P := by
    intro hh
    rw [trace_singleton hw hf ho hi hp hh,card_singleton] at hb
    exact lt_irrefl _ hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  have hn' : t ≠ ∅ := by rintro rfl; exact hn rfl
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hn'
  have hv' := hv
  obtain ⟨j,_,he⟩ := mem_image.mp ht
  rw [←he] at hv'
  obtain ⟨hl,hvi⟩ := mem_sdiff.mp (mem_sdiff.mp hv').1
  have hh : i ∈ omissions f J v := mem_omissions.mpr ⟨hi,hvi⟩
  refine ⟨_,(mem_filter.mp hl).2,hh,?_,fun h => hni (h hh)⟩
  intro k hk
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  rw [←hk'] at hv
  exact mem_omissions.mpr ⟨hk,(mem_sdiff.mp hv).2⟩

/-- The reference pays for every varying vertex of a class. -/
theorem Family.rare_inside (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) (hi : i ∈ Q) (hs : P ⊆ Q) :
    left W w f T P + 1 ≤ left W w f T Q := by
  rw [add_comm,←active_left ho hi]
  exact (a.joint_mass ho hb).trans
    (a.mono (subset_inter (living_sub hs) (traceParts_living hp)))

theorem rareRows.nonempty_drop (h : rareRows W f J r) (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hr : 0 < r) (hq : q * r ≤ J.card)
    (hp : P ∈ traceParts W f J i) (hn : P ≠ emptyTrace W f J i)
    (hb : 1 < P.card) :
    left W w f T P + q ≤ left W w f T J := by
  obtain ⟨Q,hQ,hi',hs⟩ := rare_trace_row hw a.inj ho hi hp hn hb
  linarith only [a.rare_inside ho hp hb hi' hs.1,h.drop a ho hQ hr hq]

/-- At multiplicity two the residual price grows at least linearly. -/
theorem rareRows.two_price (h : rareRows W f J 2) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hj : 1 < J.card) :
    (J.card : ℝ) ≤ 2 * left W w f T J := by
  by_cases ht : rareRows W f J 1
  · obtain ⟨P,hp⟩ := a.exists_row hj
    have hp' : (P.card : ℝ) ≤ 1 := by exact_mod_cast ht.row ho hp
    have hh := ht.pool a ho hp
    push_cast at hh
    linarith only [hp',hh,left_drop (T:=T) (w:=w) (W:=W) hp (le_refl _),
      a.remaining hp.ne,a.joint_price hj]
  unfold rareRows at ht
  push Not at ht
  obtain ⟨v,hv,hb⟩ := ht
  have hp := (mem_filter.mp hv).2
  have h₁ : ((omissions f J v).card : ℝ) ≤ 2 := by exact_mod_cast h v hv
  have hh := h.pool a ho hp
  push_cast at hh
  linarith only [h₁,hh,left_drop (T:=T) (w:=w) (W:=W) hp (le_refl _),a.joint_price hb]

/-- Focusing rules out an integer-spectrum violation if every varying
vertex is omitted by at most four labels. -/
theorem rareRows.four (h : rareRows W f J 4) (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) :
    J.card ≤ 2^⌊left W w f T J⌋₊ := by
  by_contra! hn
  obtain ⟨_,_,P,hs,a,_⟩ := (of_optima hw hr hc hf ho).focus (Nat.lt_floor_add_one _) hn
  obtain ⟨v,hv,he⟩ := a.above_quarter
  have he' : P.card < 4 * (omissions f P v).card := by exact_mod_cast he
  have := a.seventeen hw hr hc ho
  have := h.restrict hs v hv
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
