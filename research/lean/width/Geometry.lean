import DualBridge
import PolyInjective

/-! # The binary path, slot embeddings and geometrical noninteraction -/

noncomputable section
namespace Flagship.Geometry
open Finset Flagship.Dual DualBridge Template Rate Challenge
open scoped Classical

variable {k : ℕ} {B K : Type}

abbrev Encoding (k : ℕ) (B K : Type) :=
  (Poly.Point k B K × Row k) ↪ Fin (height k)

def encoding [Fintype B] [Fintype K]
    (hB : Fintype.card B = 2^k) (hK : Fintype.card K = 2^(2*k)) :
    Encoding k B K := by
  refine (Fintype.equivFinOfCardEq ?_).toEmbedding
  simp only [Poly.Point, Row, V, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, hB, hK, height]
  rw [show 5*k = k + 2*k + (k+k) by omega, pow_add, pow_add 2 k, pow_add 2 k]
  ring

def src (i : Fin (k-1)) : Fin k := ⟨i.val, by omega⟩
def dst (i : Fin (k-1)) : Fin k := ⟨i.val + 1, by omega⟩
def start (hk : 2000 ≤ k) : Fin k := ⟨0, by omega⟩
def last (hk : 2000 ≤ k) : Fin k := ⟨k-1, by omega⟩

/-- Unpack independent edge pairs and the two unused endpoint labels. -/
def labels (y : Path k) (a : Row k) (j : Fin k) : Row k :=
  (if h : 0 < j.val then (y ⟨j.val-1,by omega⟩).2 else a.1,
   if h : j.val < k-1 then (y ⟨j.val,h⟩).1 else a.2)

@[simp] lemma at_src (y : Path k) (a : Row k) (i : Fin (k-1)) :
    (labels y a (src i)).2 = (y i).1 := by
  simp [labels, src, i.isLt]

@[simp] lemma at_dst (y : Path k) (a : Row k) (i : Fin (k-1)) :
    (labels y a (dst i)).1 = (y i).2 := by
  simp [labels, dst]

lemma labels_injective (hk : 2000 ≤ k) {y z : Path k} {a b : Row k}
    (h : ∀ j, labels y a j = labels z b j) : y = z ∧ a = b := by
  constructor
  · funext i
    exact Prod.ext (by simpa using congrArg Prod.snd (h (src i)))
      (by simpa using congrArg Prod.fst (h (dst i)))
  · exact Prod.ext (by simpa [labels, start] using congrArg Prod.fst (h (start hk)))
      (by simpa [labels, last] using congrArg Prod.snd (h (last hk)))

def atRole (o : Seed k) (i : Fin (slots k)) : Fin k → Row k :=
  labels (path o.1 i) (o.2 i)

lemma pairing (o : Seed k) (e : Fin (k-1)) (i j : Fin (slots k)) :
    (atRole o i (src e)).2 ⬝ᵥ (atRole o j (dst e)).1 =
      if i = j then 1 else 0 := by
  simp only [atRole, at_src, at_dst]
  exact mem_systems.mp (o.1 e).property i j

lemma atRole_injective (hk : 2000 ≤ k) (o : Seed k) (j : Fin k) :
    Function.Injective (fun i => atRole o i j) := by
  intro a b h
  change atRole o a j = atRole o b j at h
  by_contra hn
  by_cases hj : j.val < k-1
  · let e : Fin (k-1) := ⟨j.val,hj⟩
    have eq : j = src e := rfl
    rw [eq] at h
    have H := pairing o e a b
    rw [h, pairing, if_pos rfl, if_neg hn] at H
    exact one_ne_zero H
  · let e : Fin (k-1) := ⟨j.val-1, by omega⟩
    have eq : j = dst e := by ext; simp [dst,e]; omega
    rw [eq] at h
    have H := pairing o e a b
    rw [← h, pairing, if_pos rfl, if_neg hn] at H
    exact one_ne_zero H

def layout (hk : 2000 ≤ k) (enc : Encoding k B K) (o : Seed k) :
    Layout k (Poly.Point k B K) where
  toFun z := enc (z.2, atRole o z.1 z.2.1)
  inj' := by
    rintro ⟨i,p⟩ ⟨j,p'⟩ h
    have he : (p, atRole o i p.1) = (p', atRole o j p'.1) := enc.injective h
    have hp : p = p' := congrArg Prod.fst he
    subst p'
    exact Prod.ext (atRole_injective hk o p.1 (congrArg Prod.snd he)) rfl

theorem exists_anchor [Nonempty B] [Nonempty K] (hk : 2000 ≤ k)
    (enc : Encoding k B K) :
    ∃ v : Fin (height k), ∀ o j p, layout hk enc o (j,p) ≠ v := by
  let e : Fin (k-1) := ⟨0, by omega⟩
  let p : Poly.Point k B K := (src e, Classical.arbitrary B, Classical.arbitrary K)
  refine ⟨enc (p,(0,0)), ?_⟩
  intro o j u h
  have he : (u, atRole o j u.1) = (p,(0,0)) := enc.injective h
  have hu : u = p := congrArg Prod.fst he
  subst u
  have ha : atRole o j (src e) = (0,0) := congrArg Prod.snd he
  have H := pairing o e j j
  rw [ha, if_pos rfl] at H
  simp at H


/-- Dot products force any transversal coincident with another template
to use a single slot of the latter throughout the path. -/
theorem same_slot (hk : 2000 ≤ k) (o o' : Seed k)
    (j : Fin (slots k)) (idx : Fin k → Fin (slots k))
    (h : ∀ a, atRole o j a = atRole o' (idx a) a) :
    ∀ a, idx a = idx (start hk) := by
  have step (e : Fin (k-1)) : idx (src e) = idx (dst e) := by
    have H := pairing o e j j
    rw [h, h, pairing, if_pos rfl] at H
    by_contra hn
    rw [if_neg hn] at H
    exact zero_ne_one H
  have aux (n : ℕ) (hn : n < k) : idx ⟨n,hn⟩ = idx (start hk) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let e : Fin (k-1) := ⟨n,by omega⟩
      exact (step e).symm.trans (ih (by omega))
  exact fun a => aux a.val a.isLt

variable [Field K]

theorem containment (hk : 2000 ≤ k) (enc : Encoding k B K)
    (E : Fin k × B ↪ K) (o o' : Seed k) (j : Fin (slots k))
    (u : Poly.Draw k B K) (w : Fin (slots k) → Roots.Vec K k)
    (h : ∀ p ∈ Poly.draw E u, layout hk enc o (j,p) ∈
      zeros (layout hk enc o') (Poly.graph E) w) :
    ∃ i, u.2 = w i := by
  obtain ⟨x,v⟩ := u
  have row (a : Fin k) : ∃ i : Fin (slots k),
      atRole o j a = atRole o' i a ∧
      Grid.value v (E (a,x a)) = Grid.value (w i) (E (a,x a)) := by
    obtain ⟨i,p,hp,he⟩ := h _ (Poly.draw_cell E x v a)
    have H : (p,atRole o' i p.1) =
        (Poly.cell E v a (x a),atRole o j a) := enc.injective he
    have e : p = Poly.cell E v a (x a) := congrArg Prod.fst H
    subst p
    exact ⟨i, (congrArg Prod.snd H).symm, Eq.symm hp⟩
  choose idx hi hv using row
  have id := same_slot hk o o' j idx hi
  exact ⟨idx (start hk), Poly.interpolate_unique E x
    (fun a => by simpa only [id a] using hv a)⟩

def embed (enc : Encoding k B K) (y : Path k) (a : Row k) :
    Poly.Point k B K ↪ Fin (height k) where
  toFun p := enc (p,labels y a p.1)
  inj' := fun _ _ h => congrArg Prod.fst (enc.injective h)

def project (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (r : Reference k (Poly.Draw k B K)) : Rate.Clause (height k) :=
  positives (embed enc r.1 r.2.1) (Poly.draw E r.2.2)

lemma project_mono (enc : Encoding k B K) (E : Fin k × B ↪ K)
    {r s : Reference k (Poly.Draw k B K)} (h : project enc E r ⊆ project enc E s)
    {p : Poly.Point k B K} (hp : p ∈ Poly.draw E r.2.2) :
    p ∈ Poly.draw E s.2.2 ∧ labels r.1 r.2.1 p.1 = labels s.1 s.2.1 p.1 := by
  have he : (embed enc r.1 r.2.1 p, true) ∈ project enc E s :=
    h ((Template.mem_positive _ _ _).mpr ⟨p,hp,rfl⟩)
  obtain ⟨u,hu,he'⟩ := (Template.mem_positive _ _ _).mp he
  have eq : (u, labels s.1 s.2.1 u.1) = (p,labels r.1 r.2.1 p.1) :=
    enc.injective (congrArg Prod.fst he')
  have hh : u = p := congrArg Prod.fst eq
  subst u
  exact ⟨hu, (congrArg Prod.snd eq).symm⟩

theorem project_injective (hk : 2000 ≤ k) (enc : Encoding k B K)
    (E : Fin k × B ↪ K) : Function.Injective (project enc E) := by
  intro r s h
  have labels_eq (a : Fin k) : labels r.1 r.2.1 a = labels s.1 s.2.1 a :=
    (project_mono enc E h.le (Poly.draw_cell E r.2.2.1 r.2.2.2 a)).2
  have hdraw : Poly.draw E r.2.2 = Poly.draw E s.2.2 :=
    Subset.antisymm (fun _ hp => (project_mono enc E h.le hp).1)
      (fun _ hp => (project_mono enc E h.ge hp).1)
  have hl := labels_injective hk labels_eq
  exact Prod.ext hl.1 (Prod.ext hl.2 (Poly.draw_injective E hdraw))

theorem specified [Fintype B] [Fintype K] [Nonempty B] (hk : 2000 ≤ k)
    (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (hB : Fintype.card B = 2^k) (hK : Fintype.card K = 2^(2*k)) :
    ∀ C : CNF (height k), (C.card:ℝ) ≤ 2 * blockBudget k →
      ∀ S : Finset (Fin (slots k)), S.card = half k →
        frac univ (fun o => ∀ j ∈ S, ¬ Free (layout hk enc o) (Poly.draw E) C j) ≤
          specifiedBound k := by
  have hu : (2^(3*k))^k ≤ Fintype.card (Poly.Draw k B K) := by
    unfold Poly.Draw Roots.Vec
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hB, hK,
      Fintype.card_fin, ← mul_pow, ← pow_add, show k+2*k=3*k by omega]
  exact DualBridge.specified hk hu (layout hk enc) (Poly.draw E)
    ⟨project enc E, project_injective hk enc E⟩ (fun _ _ _ => rfl)

end Flagship.Geometry
