import SixForce

/-!
# Excluding a six-point extension in a disjoint pool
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

def bounded (n : ℕ) : Prop := ∀ R, a.row a.J R → R.card ≤ n

def intersecting (n : ℕ) : Prop :=
  ∀ P Q, a.row a.J P → a.row a.J Q → P.card = n → Q.card = n → ¬ Disjoint P Q

theorem uneven (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : P.card = 12) (hq : a.row a.J Q) (hd : Disjoint P Q) :
    Q.card ≤ 11 := by
  have hn := hm _ hq
  have h : Q.card ≠ 12 := fun hh => hi P Q hp hq he hh hd
  omega

theorem twelve_price (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : P.card = 12) :
    21/11 ≤ a.x a.J P ∧ a.z P < 4 + 1/11 := by
  have h := a.price hp (b:=11) fun _ => a.uneven hm hi hp he
  rw [a.size,he] at h
  push_cast at h
  constructor <;> linarith only [h,a.split hp.sub.1,a.cap]

theorem eleven_price (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : 11 ≤ P.card) : a.z P < 25/6 := by
  have h := hm _ hp
  by_cases ht : P.card = 12
  · linarith only [(a.twelve_price hm hi hp ht).2]
  have h₁ := a.price hp (b:=12) fun R hr _ => hm R hr
  rw [a.size,show P.card = 11 by omega] at h₁
  push_cast at h₁
  linarith only [h₁,a.split hp.sub.1,a.cap]

theorem no_available (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : P.card = 12) (hq : a.row a.J Q)
    (hd : Disjoint P Q) (hq' : 9 ≤ Q.card)
    (hh : a.row P H) (hb : a.row P B) (hbh : Disjoint B H)
    (hh' : H.card = 6) (hb' : B.card = 6) (hx : a.row a.J X) (hX : P ∩ X = H)
    (hx' : ¬ X ⊆ P) (hdx : Disjoint Q X) : False := by
  have hm' := a.uneven hm hi hp he hq hd
  have hs := (a.twelve_price hm hi hp he).2
  have ht : a.z P < 5 := by linarith only [hs]
  have hu : 2/3 ≤ a.u P H := by
    linarith only [a.six_heavy ht hh hb hbh hh',hs,a.three (show 5 ≤ B.card by omega)]
  have hv : 2/3 ≤ a.u P B := by
    linarith only [a.six_heavy ht hb hh hbh.symm hb',hs,a.three (show 5 ≤ H.card by omega)]
  have hl := hm _ hx
  obtain ⟨k,hk,hkp,hkq,hkx⟩ := a.exterior (X:=X) (P:=P) (Q:=Q) (by rw [hX];omega)
  have force {p : I} := a.force_partner (k:=p) hp hq hd (by omega) hq' hh hb hbh (by omega) hb' hu
    hx hX hx' hdx
  obtain ⟨Y,hy,hdy,hY,hky⟩ := force hk hkp hkq hkx
  have hy' : ¬ Y ⊆ P := fun h => hkp (h hky)
  have hne : H ≠ B := by
    obtain ⟨p,h⟩ := hh.ne
    exact fun e => disjoint_left.mp hbh (e ▸ h) h
  by_cases h₁ : 11 ≤ X.card
  · exact a.reverse_six hp hq hd he hq' hm' hh' hne hb hb' hv hx hX h₁ hl
      (a.eleven_price hm hi hx h₁) hy hY hy' hdy (hm _ hy)
  have h₂ : 11 ≤ Y.card := by
    have hb : a.J ⊆ (P ∪ Q) ∪ ((X \ P) ∪ (Y \ P)) := by
      intro i h
      by_cases hi : i ∈ P ∪ Q
      · exact mem_union_left _ hi
      rw [mem_union,not_or] at hi
      apply mem_union_right
      by_cases ht : i ∈ X
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hi.1⟩)
      obtain ⟨Z,hz,_,hZ,hiz⟩ := force h hi.1 hi.2 ht
      have heq := a.uniq hp hb (by omega) hz hy hZ hY (fun t => hi.1 (t hiz)) hy'
      exact mem_union_right _ (mem_sdiff.mpr ⟨heq ▸ hiz,hi.1⟩)
    have hc := card_le_card hb
    rw [a.size] at hc
    have h₃ := card_union_le (P ∪ Q) ((X \ P) ∪ (Y \ P))
    rw [card_union_of_disjoint hd] at h₃
    have h₄ := card_union_le (X \ P) (Y \ P)
    rw [card_sdiff,card_sdiff,hX,hY] at h₄
    omega
  exact a.reverse_six hp hq hd he hq' hm' hb' (Ne.symm hne) hh hh' hu
    hy hY h₂ (hm _ hy) (a.eleven_price hm hi hy h₂) hx hX hx' hdx hl

/-! ## Short rows and missing incidences at a maximum of twelve -/

def internalSix (P : Finset I) := a.amt a.J fun R => R ⊆ P ∧ R.card = 6
def eights (P : Finset I) := a.amt P fun R => R.card = 8

theorem shortage (hm : a.bounded 12) (hp : a.row a.J P) {c : ℝ}
    (hc : ∀ R, a.row a.J R → Disjoint P R → (R.card:ℝ) + c ≤ 12) :
    21 * a.β a.J + 6 * a.internalSix P + c * a.x a.J P < 72 := by
  have ht : (a.J.card:ℝ) * a.β a.J + 6 * a.internalSix P + c * a.x a.J P ≤
      12 * (a.β a.J + a.z a.J) := by
    rw [a.entries,a.total,a.pool hp,internalSix,amt,amt,a.times,a.times,a.times,a.plus,a.plus]
    apply a.less
    intro R hr
    have hv : (R.card:ℝ) ≤ 12 := by exact_mod_cast hm R hr
    by_cases h : Disjoint P R
    · have hn : ¬ R ⊆ P := by
        obtain ⟨i,hi⟩ := hr.ne
        exact fun t => disjoint_left.mp h (t hi) hi
      simpa [h,hn] using hc R hr h
    by_cases he : R.card = 6
    · simp [he,h,mark]
      split <;> norm_num
    simp [he,h,hv]
  rw [a.size] at ht
  push_cast at ht
  linarith only [a.cap,ht]

theorem short_zero (hm : a.bounded 12) (hp : a.row a.J P) :
    21 * a.β a.J + 6 * a.internalSix P < 72 := by
  have h := a.shortage hm hp (c:=0) fun R hr _ => by
    rw [add_zero];exact_mod_cast hm _ hr
  simpa using h

theorem short_one (hm : a.bounded 12) (hi : a.intersecting 12)
    (hp : a.row a.J P) (he : P.card = 12) :
    21 * a.β a.J + 6 * a.internalSix P + 21/11 < 72 := by
  have h := a.shortage hm hp (c:=1) fun R hr hd => by
    exact_mod_cast (show R.card + 1 ≤ 12 by have := a.uneven hm hi hp he hr hd; omega)
  linarith only [h,(a.twelve_price hm hi hp he).1]

theorem internal_bound (_hp : a.row a.J P) (hq : a.row a.J Q)
    (hd : Disjoint P Q) (he : P.card = 12) :
    1 + a.u a.J P + a.internalSix P ≤ a.x a.J Q := by
  have hl := a.fifteen hq
  obtain ⟨i,hi,hi',hi'',_⟩ := a.exterior (P:=P) (Q:=Q) (X:=∅) (by simp;omega)
  exact a.two_classes hq hi hi'' (F:=fun R => R = P) (G:=fun R => R ⊆ P ∧ R.card = 6)
    (fun R _ h => by rw [h];exact ⟨hd.symm,hi'⟩)
    (fun R _ h => ⟨hd.symm.mono_right h.1,fun t => hi' (h.1 t)⟩)
    (fun R _ h t => by have := t.2; rw [h,he] at this;omega)

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
