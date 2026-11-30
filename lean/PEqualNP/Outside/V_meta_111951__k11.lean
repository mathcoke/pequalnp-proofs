import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_111951__k11_aux.Floor

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

end PEqualNP.Outside.V_meta_111951__k11_aux.Floor

namespace PEqualNP.Outside.V_meta_111951__k11_aux.Forced

def forceBits {n : Nat} (w : BitVec n) (next : BitVec n → Bool) : Bool :=
  match w.toNat with
  | 0 => next (BitVec.ofNat n 0)
  | k+1 => next (BitVec.ofNat n (k+1))

theorem forceBits_eq {n : Nat} (w : BitVec n) (next : BitVec n → Bool) :
    forceBits w next = next w := by
  unfold forceBits
  generalize hw : w.toNat = v
  cases v <;> simp only [←hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end PEqualNP.Outside.V_meta_111951__k11_aux.Forced

namespace PEqualNP.Outside.V_meta_111951__k11_aux.FSearch
open PEqualNP.Outside.V_meta_111951__k11_aux.Floor

def dispatchFast (extra : Nat) (next : Nat → List W → Bool) (a b : W) (r : List W) : Bool :=
  PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits (cuts r) fun base =>
    (ops a b).any fun w =>
      PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits w fun u =>
        PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits (sep u ||| base) fun v =>
          ((v == -1) && next extra (u :: r)) ||
          ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (u :: a :: r)) ||
            ((v ||| sep b == -1) && next (extra - 1) (u :: b :: r)))) ||
          ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (u :: a :: b :: r))

theorem dispatchFast_eq (extra : Nat) (next : Nat → List W → Bool) (a b : W) (r : List W) :
    dispatchFast extra next a b r = dispatch extra next a b r := by
  simp only [dispatchFast, PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits_eq, dispatch]

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatchFast extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps g k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, dispatchFast_eq, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def fingerprint (ws : List W) : Fin 257 :=
  ⟨(ws.foldl (fun n w => n + w.toNat) 0) % 257, Nat.mod_lt _ (by decide)⟩

def key (k : Nat) (ws : List W) : Fin 257 :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then fingerprint ws else 0

def canonical (ws : List W) : List W :=
  List.insertionSort (fun a b => a.toNat ≤ b.toNat) ws

theorem canonical_perm (ws : List W) : (canonical ws).Perm ws :=
  List.perm_insertionSort _ ws

theorem canonical_set (ws : List W) : (canonical ws).toFinset=ws.toFinset := by
  ext x
  simpa only [List.mem_toFinset] using ((canonical_perm ws).mem_iff (a := x))

def normalized (k : Nat) (ws : List W) : List W :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then canonical ws else ws

theorem normalized_set (k : Nat) (ws : List W) : (normalized k ws).toFinset=ws.toFinset := by
  unfold normalized
  split
  · exact canonical_set ws
  · rfl

def raw (table : Nat → Fin 257 → List (List W)) : Nat → Nat → List W → Bool
  | 0, _, ws => ws == [goal] || ws == [~~~goal]
  | k+1, extra, ws => probe (fun e w =>
      if w.Nodup then
        let target := normalized k w
        if (table k (key k w)).any (fun v => v == target) then false else raw table k e w
      else false) extra ws

def run (table : Nat → Fin 257 → List (List W)) (k extra : Nat) (ws : List W) : Bool :=
  if ws.Nodup then
    let target := normalized k ws
    if (table k (key k ws)).any (fun v => v == target) then false else raw table k extra ws
  else false

def validNode (table : Nat → Fin 257 → List (List W)) (k : Nat) (ws : List W) : Bool :=
  decide ws.Nodup && decide (ws.length ≤ k+1) && (raw table k (k+1-ws.length) ws == false)

def Valid (table : Nat → Fin 257 → List (List W)) : Prop :=
  ∀ k b ws, ws ∈ table k b → validNode table k ws = true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem complete (table : Nat → Fin 257 → List (List W)) (valid : Valid table)
    {g : W} (hg : g = goal ∨ g = ~~~goal) (n : Nat) :
    ∀ (ws : List W) (extra : Nat), ws.Nodup → extra+ws.length=n+1 →
      live basicOps g n ws.toFinset → run table n extra ws = true := by
  induction n with
  | zero =>
    intro ws extra hn room h
    have rawYes (v : List W) (hv : v.Nodup) (he : live basicOps g 0 v.toFinset) :
        raw table 0 extra v = true := by
      rcases hg with rfl | rfl <;> simp [raw, hv, singleton_list hv he]
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid 0 _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized 0 ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g 0 v.toFinset := by rw [same]; exact h
      have yes := rawYes v val.1.1 liveV
      have yes' : raw table 0 (1-v.length) v = true := by
        simpa only [raw] using yes
      rw [val.2] at yes'
      contradiction
    · exact rawYes ws hn h
  | succ k ih =>
    intro ws extra hn room h
    have rawYes (v : List W) (e : Nat) (hv : v.Nodup) (hr : e+v.length=k+2)
        (he : live basicOps g (k+1) v.toFinset) : raw table (k+1) e v = true := by
      rw [raw]
      apply probe_complete hg v _ hv hr he
      intro w e hnd room h
      exact ih w e hnd room h
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid (k+1) _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized (k+1) ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g (k+1) v.toFinset := by rw [same]; exact h
      have yes := rawYes v (k+2-v.length) val.1.1 (by omega) liveV
      rw [val.2] at yes
      contradiction
    · exact rawYes ws extra hn room h

def blockValid (table : Nat → Fin 257 → List (List W)) (k start : Nat) : Bool :=
  (List.finRange 1).all fun i =>
    if h : start+i.val < 257 then
      (table k ⟨start+i.val,h⟩).all (validNode table k)
    else true

theorem block_sound (table : Nat → Fin 257 → List (List W)) (k : Nat)
    (b : Fin 257) (ws : List W)
    (checked : blockValid table k (1*(b.val/1)) = true) (mem : ws ∈ table k b) :
    validNode table k ws = true := by
  let i : Fin 1 := ⟨b.val % 1,Nat.mod_lt _ (by decide)⟩
  have eq : 1*(b.val/1)+i.val=b.val := by dsimp [i]; omega
  have small : 1*(b.val/1)+i.val<257 := by rw [eq]; exact b.isLt
  have item := List.all_eq_true.mp checked i (by simp)
  simp only [dif_pos small] at item
  have same : (⟨1*(b.val/1)+i.val,small⟩ : Fin 257) = b := Fin.ext eq
  rw [same] at item
  exact List.all_eq_true.mp item ws mem

end PEqualNP.Outside.V_meta_111951__k11_aux.FSearch

namespace PEqualNP.Outside.V_meta_111951__k11_aux.Free
open PEqualNP.Outside.V_meta_111951__k11_aux.Floor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(0xffff82385ac1e554#64 ++ 0xf4ffc384ae55e719#64 ++ 0xffffa0184ac5371c#64 ++ 0xbca9cf809e55c519#64: BitVec 256),
(0xffffa7a96b08f71b#64 ++ 0x69bd421d2a5996e1#64 ++ 0xffff81e38b00f71f#64 ++ 0x3a950305605992c1#64: BitVec 256),
(0x00000cc093f71caf#64 ++ 0xbb7010ec55f158d2#64 ++ 0x0000000003f01800#64 ++ 0x1b110200047008c0#64: BitVec 256),
(0x00000990487940af#64 ++ 0x6fb6858779e7a166#64 ++ 0x000041fc0c0920be#64 ++ 0xe42615057987a026#64: BitVec 256),
(0x000051fef619f940#64 ++ 0xf0846e2afd0a969c#64 ++ 0x000001fff001c020#64 ++ 0xc4000408f9081614#64: BitVec 256),
(0xffffff172dae8650#64 ++ 0x044bbd53829e692d#64 ++ 0x00007e00000e00c0#64 ++ 0x0040181202826128#64: BitVec 256)]

def a0 : W := 0
def a1 : W := (0xffff82385ac1e554#64 ++ 0xf4ffc384ae55e719#64 ++ 0xffffa0184ac5371c#64 ++ 0xbca9cf809e55c519#64: BitVec 256)
def a2 : W := (0xffffa7a96b08f71b#64 ++ 0x69bd421d2a5996e1#64 ++ 0xffff81e38b00f71f#64 ++ 0x3a950305605992c1#64: BitVec 256)
def a3 : W := (0x00000cc093f71caf#64 ++ 0xbb7010ec55f158d2#64 ++ 0x0000000003f01800#64 ++ 0x1b110200047008c0#64: BitVec 256)
def a4 : W := (0x00000990487940af#64 ++ 0x6fb6858779e7a166#64 ++ 0x000041fc0c0920be#64 ++ 0xe42615057987a026#64: BitVec 256)
def a5 : W := (0x000051fef619f940#64 ++ 0xf0846e2afd0a969c#64 ++ 0x000001fff001c020#64 ++ 0xc4000408f9081614#64: BitVec 256)
def a6 : W := (0xffffff172dae8650#64 ++ 0x044bbd53829e692d#64 ++ 0x00007e00000e00c0#64 ++ 0x0040181202826128#64: BitVec 256)
def a7 : W := (a1 &&& a2)
def a8 : W := (a1 ||| a2)
def a9 : W := (a1 &&& (~~~a2))
def b0 : W := (a2 &&& (~~~a1))
def b1 : W := (a1 &&& a3)
def b2 : W := (a1 ||| a3)
def b3 : W := (a1 &&& (~~~a3))
def b4 : W := (a3 &&& (~~~a1))
def b5 : W := (a1 &&& a4)
def b6 : W := (a1 ||| a4)
def b7 : W := (a1 &&& (~~~a4))
def b8 : W := (a4 &&& (~~~a1))
def b9 : W := (a1 &&& a5)
def c0 : W := (a1 ||| a5)
def c1 : W := (a1 &&& (~~~a5))
def c2 : W := (a5 &&& (~~~a1))
def c3 : W := (a1 &&& a6)
def c4 : W := (a1 ||| a6)
def c5 : W := (a1 &&& (~~~a6))
def c6 : W := (a6 &&& (~~~a1))
def c7 : W := (a2 &&& a3)
def c8 : W := (a2 ||| a3)
def c9 : W := (a2 &&& (~~~a3))
def d0 : W := (a3 &&& (~~~a2))
def d1 : W := (a2 &&& a4)
def d2 : W := (a2 ||| a4)
def d3 : W := (a2 &&& (~~~a4))
def d4 : W := (a4 &&& (~~~a2))
def d5 : W := (a2 &&& a5)
def d6 : W := (a2 ||| a5)
def d7 : W := (a2 &&& (~~~a5))
def d8 : W := (a5 &&& (~~~a2))
def d9 : W := (a2 &&& a6)
def e0 : W := (a2 ||| a6)
def e1 : W := (a2 &&& (~~~a6))
def e2 : W := (a6 &&& (~~~a2))
def e3 : W := (a3 &&& a4)
def e4 : W := (a3 ||| a4)
def e5 : W := (a3 &&& (~~~a4))
def e6 : W := (a4 &&& (~~~a3))
def e7 : W := (a3 &&& a5)
def e8 : W := (a3 ||| a5)
def e9 : W := (a3 &&& (~~~a5))
def f0 : W := (a5 &&& (~~~a3))
def f1 : W := (a3 &&& a6)
def f2 : W := (a3 ||| a6)
def f3 : W := (a3 &&& (~~~a6))
def f4 : W := (a6 &&& (~~~a3))
def f5 : W := (a4 &&& a5)
def f6 : W := (a4 ||| a5)
def f7 : W := (a4 &&& (~~~a5))
def f8 : W := (a5 &&& (~~~a4))
def f9 : W := (a4 &&& a6)
def g0 : W := (a4 ||| a6)
def g1 : W := (a4 &&& (~~~a6))
def g2 : W := (a6 &&& (~~~a4))
def g3 : W := (a5 &&& a6)
def g4 : W := (a5 ||| a6)
def g5 : W := (a5 &&& (~~~a6))
def g6 : W := (a6 &&& (~~~a5))
def g7 : W := (a1 ||| c7)
def g8 : W := (a1 &&& (~~~c7))
def g9 : W := (a1 ||| c8)
def h0 : W := (a1 &&& c9)
def h1 : W := (c9 &&& (~~~a1))
def h2 : W := (a1 ||| d0)
def h3 : W := (a1 &&& (~~~d0))
def h4 : W := (d1 &&& (~~~a1))
def h5 : W := (a1 &&& d2)
def h6 : W := (d2 &&& (~~~a1))
def h7 : W := (a1 &&& d3)
def h8 : W := (a1 &&& d4)
def h9 : W := (a1 &&& d5)
def i0 : W := (d5 &&& (~~~a1))
def i1 : W := (a1 ||| d7)
def i2 : W := (a1 &&& (~~~d7))
def i3 : W := (a1 &&& d8)
def i4 : W := (a1 ||| d8)
def i5 : W := (a1 &&& (~~~d8))
def i6 : W := (d8 &&& (~~~a1))
def i7 : W := (a1 &&& d9)
def i8 : W := (a1 ||| d9)
def i9 : W := (a1 &&& (~~~d9))
def j0 : W := (d9 &&& (~~~a1))
def j1 : W := (a1 &&& e0)
def j2 : W := (e0 &&& (~~~a1))
def j3 : W := (e2 &&& (~~~a1))
def j4 : W := (a1 &&& e3)
def j5 : W := (a1 ||| e3)
def j6 : W := (a1 &&& (~~~e3))
def j7 : W := (e3 &&& (~~~a1))
def j8 : W := (a1 &&& e5)
def j9 : W := (a1 ||| e5)
def k0 : W := (a1 &&& (~~~e5))
def k1 : W := (e5 &&& (~~~a1))
def k2 : W := (a1 &&& e7)
def k3 : W := (a1 ||| e7)
def k4 : W := (a1 &&& (~~~e7))
def k5 : W := (e7 &&& (~~~a1))
def k6 : W := (a1 ||| e8)
def k7 : W := (a1 &&& e9)
def k8 : W := (a1 ||| e9)
def k9 : W := (a1 &&& (~~~e9))
def l0 : W := (e9 &&& (~~~a1))
def l1 : W := (a1 &&& f0)
def l2 : W := (f0 &&& (~~~a1))
def l3 : W := (a1 &&& f1)
def l4 : W := (a1 ||| f1)
def l5 : W := (a1 &&& (~~~f1))
def l6 : W := (f1 &&& (~~~a1))
def l7 : W := (a1 ||| f2)
def l8 : W := (a1 &&& (~~~f2))
def l9 : W := (a1 &&& f3)
def m0 : W := (a1 ||| f3)
def m1 : W := (a1 &&& (~~~f3))
def m2 : W := (f3 &&& (~~~a1))
def m3 : W := (f4 &&& (~~~a1))
def m4 : W := (f5 &&& (~~~a1))
def m5 : W := (a1 &&& f6)
def m6 : W := (f6 &&& (~~~a1))
def m7 : W := (a1 &&& f7)
def m8 : W := (f8 &&& (~~~a1))
def m9 : W := (a1 &&& f9)
def n0 : W := (a1 ||| g0)
def n1 : W := (g1 &&& (~~~a1))
def n2 : W := (a1 ||| g2)
def n3 : W := (a1 &&& (~~~g2))
def n4 : W := (a1 &&& g3)
def n5 : W := (a1 ||| g3)
def n6 : W := (a1 &&& (~~~g3))
def n7 : W := (g3 &&& (~~~a1))
def n8 : W := (a1 &&& g4)
def n9 : W := (a1 ||| g4)
def o0 : W := (a1 &&& (~~~g4))
def o1 : W := (g4 &&& (~~~a1))
def o2 : W := (a1 &&& g5)
def o3 : W := (g5 &&& (~~~a1))
def o4 : W := (g6 &&& (~~~a1))
def o5 : W := (a2 ||| b1)
def o6 : W := (a2 &&& (~~~b1))
def o7 : W := (a2 ||| b4)
def o8 : W := (a2 &&& (~~~b4))
def o9 : W := (a2 ||| c2)
def p0 : W := (a2 &&& (~~~c2))
def p1 : W := (a2 &&& c4)
def p2 : W := (c4 &&& (~~~a2))
def p3 : W := (a2 &&& e3)
def p4 : W := (a2 ||| e3)
def p5 : W := (a2 &&& (~~~e3))
def p6 : W := (e3 &&& (~~~a2))
def p7 : W := (a2 ||| e4)
def p8 : W := (a2 &&& e5)
def p9 : W := (a2 ||| e5)
def q0 : W := (a2 &&& (~~~e5))
def q1 : W := (e5 &&& (~~~a2))
def q2 : W := (a2 &&& e7)
def q3 : W := (a2 ||| e7)
def q4 : W := (a2 &&& (~~~e7))
def q5 : W := (e7 &&& (~~~a2))
def q6 : W := (a2 &&& (~~~e8))
def q7 : W := (a2 &&& e9)
def q8 : W := (a2 ||| e9)
def q9 : W := (a2 &&& (~~~e9))
def r0 : W := (e9 &&& (~~~a2))
def r1 : W := (a2 &&& f0)
def r2 : W := (f0 &&& (~~~a2))
def r3 : W := (a2 &&& f1)
def r4 : W := (a2 ||| f1)
def r5 : W := (a2 &&& (~~~f1))
def r6 : W := (f1 &&& (~~~a2))
def r7 : W := (a2 ||| f2)
def r8 : W := (a2 &&& (~~~f2))
def r9 : W := (a2 &&& f3)
def s0 : W := (a2 ||| f3)
def s1 : W := (a2 &&& (~~~f3))
def s2 : W := (f3 &&& (~~~a2))
def s3 : W := (a2 &&& f4)
def s4 : W := (f5 &&& (~~~a2))
def s5 : W := (a2 ||| f6)
def s6 : W := (a2 &&& (~~~f6))
def s7 : W := (a2 &&& f7)
def s8 : W := (f8 &&& (~~~a2))
def s9 : W := (a2 &&& f9)
def t0 : W := (a2 ||| g0)
def t1 : W := (g1 &&& (~~~a2))
def t2 : W := (a2 &&& g2)
def t3 : W := (g2 &&& (~~~a2))
def t4 : W := (a2 &&& g3)
def t5 : W := (a2 ||| g3)
def t6 : W := (a2 &&& (~~~g3))
def t7 : W := (g3 &&& (~~~a2))
def t8 : W := (a2 &&& g4)
def t9 : W := (a2 ||| g4)
def u0 : W := (a2 &&& (~~~g4))
def u1 : W := (g4 &&& (~~~a2))
def u2 : W := (a2 &&& g5)
def u3 : W := (g5 &&& (~~~a2))
def u4 : W := (a2 &&& g6)
def u5 : W := (a3 ||| d9)
def u6 : W := (a3 &&& (~~~d9))
def u7 : W := (a3 &&& f5)
def u8 : W := (a3 &&& f6)
def u9 : W := (a3 ||| f6)
def v0 : W := (a3 &&& (~~~f6))
def v1 : W := (a3 &&& f7)
def v2 : W := (f7 &&& (~~~a3))
def v3 : W := (a3 &&& f8)
def v4 : W := (a3 &&& f9)
def v5 : W := (a3 &&& (~~~g0))
def v6 : W := (a3 &&& g1)
def v7 : W := (a3 &&& g2)
def v8 : W := (g2 &&& (~~~a3))
def v9 : W := (a3 ||| g3)
def w0 : W := (a3 ||| g4)
def w1 : W := (a3 &&& (~~~g4))
def w2 : W := (g5 &&& (~~~a3))
def w3 : W := (a4 &&& b2)
def w4 : W := (b2 &&& (~~~a4))
def w5 : W := (a4 ||| b9)
def w6 : W := (a4 &&& (~~~b9))
def w7 : W := (a4 ||| c2)
def w8 : W := (a4 &&& (~~~c2))
def w9 : W := (a4 ||| c6)
def x0 : W := (a4 &&& (~~~c6))
def x1 : W := (a4 ||| c9)
def x2 : W := (a4 &&& (~~~c9))
def x3 : W := (a4 ||| d5)
def x4 : W := (a4 &&& (~~~d5))
def x5 : W := (a4 ||| d8)
def x6 : W := (a4 &&& (~~~d8))
def x7 : W := (a4 ||| d9)
def x8 : W := (a4 &&& (~~~d9))
def x9 : W := (a4 ||| e7)
def y0 : W := (a4 &&& (~~~e7))
def y1 : W := (a4 ||| f0)
def y2 : W := (a4 &&& (~~~f0))
def y3 : W := (a4 ||| f1)
def y4 : W := (a4 &&& (~~~f1))
def y5 : W := (a4 &&& f2)
def y6 : W := (f2 &&& (~~~a4))
def y7 : W := (a4 &&& g3)
def y8 : W := (a4 ||| g3)
def y9 : W := (a4 &&& (~~~g3))
def z0 : W := (g3 &&& (~~~a4))
def z1 : W := (a4 ||| g4)
def z2 : W := (a4 &&& (~~~g4))
def z3 : W := (a4 ||| g5)
def z4 : W := (a4 &&& (~~~g5))
def z5 : W := (g6 &&& (~~~a4))
def z6 : W := (a5 &&& b2)
def z7 : W := (a5 ||| d9)
def z8 : W := (a5 &&& (~~~d9))
def z9 : W := (a5 ||| e3)
def a10 : W := (a5 &&& (~~~e3))
def a11 : W := (a5 ||| f1)
def a12 : W := (a6 &&& c8)
def a13 : W := (a6 ||| e3)
def a14 : W := (a6 &&& (~~~e3))
def a15 : W := (a6 ||| e7)
def a16 : W := (b2 &&& f6)
def a17 : W := (b9 ||| f7)
def a18 : W := (f6 &&& (~~~c6))
def a19 : W := (f7 &&& (~~~c6))
def a20 : W := (f6 &&& (~~~c9))
def a21 : W := (f2 &&& f6)
def a22 : W := (a2 &&& (~~~l2))
def a23 : W := (a2 &&& l7)
def a24 : W := (a3 ||| i2)
def a25 : W := (a3 ||| m5)
def a26 : W := (a3 ||| n8)
def a27 : W := (a3 ||| p1)
def a28 : W := (a3 ||| t8)
def a29 : W := (a3 &&& z1)
def a30 : W := (a4 ||| a12)
def a31 : W := (a5 &&& (~~~h1))
def a32 : W := (a5 &&& l7)
def a33 : W := (a5 ||| w3)
def a34 : W := (a5 ||| x0)
def a35 : W := (a5 ||| a12)
def a36 : W := (a6 ||| u8)
def a37 : W := (b2 &&& w5)
def a38 : W := (b2 &&& x1)
def a39 : W := (b2 &&& x3)
def a40 : W := (b2 &&& y1)
def a41 : W := (b2 &&& (~~~y6))
def a42 : W := (b2 &&& z3)
def a43 : W := (b2 &&& a17)
def a44 : W := (b2 &&& a18)
def a45 : W := (b9 ||| a19)
def a46 : W := (h8 ||| z9)
def a47 : W := (h9 ||| u5)
def a48 : W := (m9 ||| z9)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer4 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [] else []) else (if b < 3 then [] else [])) else (if b < 6 then (if b < 5 then [] else []) else (if b < 7 then [[f6,e8,a1,a2,a36]] else []))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else []) else (if b < 11 then [] else [])) else (if b < 14 then (if b < 13 then [] else []) else (if b < 15 then [] else [])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [] else []) else (if b < 19 then [] else [[a40,a3,a5,a2,a6]])) else (if b < 22 then (if b < 21 then [[f6,e8,b2,c8,a6]] else []) else (if b < 23 then [] else []))) else (if b < 28 then (if b < 26 then (if b < 25 then [] else []) else (if b < 27 then [] else [[a3,a5,a38,c9,a6]])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [] else []))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [] else [[y5,a5,b2,c8,a6]]) else (if b < 35 then [[a4,a5,b3,a27,a6]] else [])) else (if b < 38 then (if b < 37 then [] else []) else (if b < 39 then [[a44,a3,a5,a2,a6]] else []))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else []) else (if b < 43 then [] else [])) else (if b < 46 then (if b < 45 then [] else [[a16,a3,e8,a2,a6]]) else (if b < 47 then [[a4,a1,c8,f2,a35]] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else []) else (if b < 51 then [] else [])) else (if b < 54 then (if b < 53 then [] else [[a3,a48,a1,a2,a6]]) else (if b < 55 then [] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [] else []) else (if b < 59 then [] else [])) else (if b < 62 then (if b < 61 then [[a5,a21,a1,c8,a6]] else []) else (if b < 63 then [] else [[b9,a3,a33,a2,a6],[a43,a3,a5,a2,a6],[a3,a5,h5,a2,a13]])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else []) else (if b < 67 then [] else [])) else (if b < 70 then (if b < 69 then [] else []) else (if b < 71 then [[a4,a5,b2,a28,a6]] else []))) else (if b < 76 then (if b < 74 then (if b < 73 then [[a4,a5,j1,u5,a6]] else []) else (if b < 75 then [[a16,a3,a5,c9,a6]] else [])) else (if b < 78 then (if b < 77 then [] else []) else (if b < 79 then [] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [] else []) else (if b < 83 then [] else [])) else (if b < 86 then (if b < 85 then [] else []) else (if b < 87 then [] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else [[n3,a3,a5,a2,a13],[a4,a5,a1,c8,a36]]) else (if b < 91 then [] else [])) else (if b < 94 then (if b < 93 then [] else [[a5,a20,a1,c8,a6],[a5,f6,a1,c8,a36]]) else (if b < 95 then [[x0,a3,a5,p1,a6]] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else [[a3,a46,a1,a2,a6]]) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [[a39,a3,a5,a2,a6]] else []) else (if b < 103 then [[a4,a5,a26,c8,a6]] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else []) else (if b < 107 then [] else [])) else (if b < 110 then (if b < 109 then [] else []) else (if b < 111 then [] else [])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else [[a4,z9,b2,c8,a6]]) else (if b < 115 then [[a4,a3,i5,z7,a6]] else [])) else (if b < 118 then (if b < 117 then [] else [[a42,a3,a5,a2,a6]]) else (if b < 119 then [] else [[m5,u8,e8,a2,a6],[m5,a3,z9,a2,a6]]))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else []) else (if b < 123 then [[w3,a3,a5,a23,a6]] else [])) else (if b < 126 then (if b < 125 then [] else []) else (if b < 127 then [[a37,a3,a5,a2,a6]] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [] else []) else (if b < 131 then [] else [])) else (if b < 134 then (if b < 133 then [[a16,a3,a5,c8,a6]] else [[w3,a3,a5,p1,a6]]) else (if b < 135 then [[x2,a5,b2,c8,a6]] else []))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else [[x0,a3,a5,p0,a6]]) else (if b < 139 then [] else [])) else (if b < 142 then (if b < 141 then [] else [[a41,a3,a5,a2,a6]]) else (if b < 143 then [] else [[a3,a5,a38,a2,a6]])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [] else []) else (if b < 147 then [] else [])) else (if b < 150 then (if b < 149 then [] else []) else (if b < 151 then [] else [[w3,a3,a31,a2,a6],[w3,a3,a5,a22,a6]]))) else (if b < 156 then (if b < 154 then (if b < 153 then [] else []) else (if b < 155 then [] else [])) else (if b < 158 then (if b < 157 then [] else []) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [] else []) else (if b < 163 then [] else [])) else (if b < 166 then (if b < 165 then [] else []) else (if b < 167 then [] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else []) else (if b < 171 then [[m5,a3,a5,a2,a36]] else [])) else (if b < 174 then (if b < 173 then [] else []) else (if b < 175 then [] else [])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [[w3,a3,a5,p0,a6]] else []) else (if b < 179 then [] else [[b9,a3,a34,a2,a6],[a45,a3,a5,a2,a6]])) else (if b < 182 then (if b < 181 then [] else []) else (if b < 183 then [] else [[a3,z9,h5,a2,a6]]))) else (if b < 188 then (if b < 186 then (if b < 185 then [] else []) else (if b < 187 then [] else [])) else (if b < 190 then (if b < 189 then [[m5,a29,a5,a2,a6]] else []) else (if b < 191 then [[z6,a3,a33,a2,a6],[u8,a25,a5,a2,a6],[a16,a3,a5,a2,a6]] else [])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [] else []) else (if b < 195 then [] else [[a4,a5,a1,a47,a6]])) else (if b < 198 then (if b < 197 then [[a4,a24,a5,c8,a6]] else []) else (if b < 199 then [] else [[w3,a3,a32,a2,a6]]))) else (if b < 204 then (if b < 202 then (if b < 201 then [] else []) else (if b < 203 then [] else [])) else (if b < 206 then (if b < 205 then [] else []) else (if b < 207 then [[m5,u8,a5,c8,a6]] else [])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [] else [[n3,a3,z9,a2,a6]]) else (if b < 211 then [] else [])) else (if b < 214 then (if b < 213 then [] else []) else (if b < 215 then [] else []))) else (if b < 220 then (if b < 218 then (if b < 217 then [] else []) else (if b < 219 then [] else [[a4,a5,i5,u5,a6]])) else (if b < 222 then (if b < 221 then [] else []) else (if b < 223 then [] else []))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [[a4,a3,j1,z7,a6]] else []) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [] else []) else (if b < 231 then [] else [[a5,a1,a30,c8,f2]]))) else (if b < 236 then (if b < 234 then (if b < 233 then [] else []) else (if b < 235 then [] else [])) else (if b < 238 then (if b < 237 then [] else []) else (if b < 239 then [] else [])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [[a16,a3,f0,a2,a6]] else []) else (if b < 247 then [] else []))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else []) else (if b < 251 then [[a4,a5,b2,c8,a13]] else [])) else (if b < 254 then (if b < 253 then [] else []) else (if b < 255 then [] else (if b < 256 then [] else [[m5,a3,a5,a2,a13]])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer5 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [] else []) else (if b < 3 then [[a4,a3,h6,a5,a2,a6]] else [[a3,f0,f6,a1,a2,a6]])) else (if b < 6 then (if b < 5 then [[a4,a3,a5,a1,q4,a6]] else []) else (if b < 7 then [] else [[a4,a3,a5,o1,a2,a6]]))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else []) else (if b < 11 then [] else [])) else (if b < 14 then (if b < 13 then [] else []) else (if b < 15 then [[a4,a3,a5,a1,r4,a6],[a3,a5,w7,a1,a2,a6]] else [])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [] else [[x3,a3,a5,a1,a2,a6]]) else (if b < 19 then [[z3,a3,a5,a1,a2,a6]] else [])) else (if b < 22 then (if b < 21 then [[a4,a3,a5,b2,a2,a6]] else [[a4,a3,a11,a1,a2,a6]]) else (if b < 23 then [] else []))) else (if b < 28 then (if b < 26 then (if b < 25 then [[a3,a5,f6,b2,a2,a6]] else [[f7,a3,f6,a1,a2,a6]]) else (if b < 27 then [[w8,a3,a5,a1,a2,a6]] else [[a4,a3,a5,a1,q9,a6]])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [] else [[f7,a3,a5,a1,c9,a6]]))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [] else []) else (if b < 35 then [[a4,a3,a5,a1,a2,a13]] else [[a3,a5,y1,a1,a2,a6]])) else (if b < 38 then (if b < 37 then [[a4,a3,a5,a1,o7,a6],[a4,a3,a5,h2,a2,a6]] else []) else (if b < 39 then [[a4,a3,a5,k9,a2,a6]] else []))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else []) else (if b < 43 then [[f7,a3,f6,b3,a2,a6]] else [[a4,a3,a5,j1,a2,a6]])) else (if b < 46 then (if b < 45 then [[a3,a5,a1,a2,x1,a6]] else [[a4,a5,b3,b2,c9,a6]]) else (if b < 47 then [] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [[a4,a3,a5,a1,t5,a6]] else []) else (if b < 51 then [[f3,a4,a5,a1,c8,f2],[y4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,a2,a14]] else [])) else (if b < 54 then (if b < 53 then [] else [[a4,a3,a5,a1,o5,a6],[a4,a5,a1,c8,a6,f2]]) else (if b < 55 then [] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [] else []) else (if b < 59 then [] else [[x2,a3,a5,a1,c9,a6]])) else (if b < 62 then (if b < 61 then [] else [[a4,a3,a5,j9,a2,a6],[a3,f6,e8,a1,a2,a6]]) else (if b < 63 then [[a4,a3,a5,l5,a2,a6]] else [[a4,a3,a5,u1,a1,a6]])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else []) else (if b < 67 then [[w6,a3,a5,a1,a2,a6]] else [])) else (if b < 70 then (if b < 69 then [[f3,a4,a5,a1,c8,a6]] else []) else (if b < 71 then [[a4,a3,a5,g8,a2,a6],[a4,a3,a5,a1,o6,a6]] else [[i2,a4,a3,a5,a2,a6],[a4,a3,a5,a2,n5,a6]]))) else (if b < 76 then (if b < 74 then (if b < 73 then [[a4,a3,a5,k3,a2,a6]] else [[v2,a3,f6,a1,a2,a6]]) else (if b < 75 then [[y5,a3,a5,a1,a2,a6]] else [[a4,a3,a5,a1,s0,a6]])) else (if b < 78 then (if b < 77 then [] else [[x0,a3,a5,a1,a2,a6]]) else (if b < 79 then [] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [] else []) else (if b < 83 then [] else [[a4,a3,a5,p2,a1,a6]])) else (if b < 86 then (if b < 85 then [[a4,a3,a5,m0,a2,a6]] else []) else (if b < 87 then [[a4,a3,a5,a1,c9,a6]] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else [[f7,a3,a5,a1,c8,a6]]) else (if b < 91 then [[a4,a3,z8,a1,a2,a6],[a4,a3,a5,a1,t6,a6],[a3,a5,f6,a1,c9,a6]] else [])) else (if b < 94 then (if b < 93 then [] else [[a4,a3,a5,a1,s1,a6]]) else (if b < 95 then [[a4,a3,a5,h3,a2,a6]] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else []) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [[m5,a4,a3,a5,a2,a6],[f7,a3,f6,b2,a2,a6]] else []) else (if b < 103 then [[a4,a3,a5,m1,a2,a6]] else [[a4,a3,a5,b3,c9,a6],[a4,a5,b3,b2,c8,a6]]))) else (if b < 108 then (if b < 106 then (if b < 105 then [[m5,a3,a5,f6,a2,a6]] else []) else (if b < 107 then [[f7,a5,b3,b2,a2,a6]] else [])) else (if b < 110 then (if b < 109 then [[a4,a3,a5,a1,q0,a6]] else []) else (if b < 111 then [] else [[a4,a3,a1,a2,z7,a6]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else [[a4,a3,a5,n6,a2,a6]]) else (if b < 115 then [] else [])) else (if b < 118 then (if b < 117 then [[w3,a3,a5,a1,a2,a6],[x9,a3,a5,a1,a2,a6],[f0,f6,e8,a1,a2,a6]] else []) else (if b < 119 then [] else [[a4,a3,a5,n8,a2,a6]]))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else []) else (if b < 123 then [] else [])) else (if b < 126 then (if b < 125 then [] else []) else (if b < 127 then [[a4,a3,a5,k4,a2,a6],[a3,y3,a5,a1,a2,a6]] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [] else []) else (if b < 131 then [] else [])) else (if b < 134 then (if b < 133 then [] else [[a3,a5,y8,a1,a2,a6]]) else (if b < 135 then [[a4,a3,a5,m6,a2,a6],[a3,a5,x5,a1,a2,a6]] else []))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else [[w5,a3,a5,a1,a2,a6]]) else (if b < 139 then [[a4,a3,a5,l4,a2,a6],[a3,a5,m6,f6,a2,a6]] else [[a4,a3,a5,a1,q8,a6]])) else (if b < 142 then (if b < 141 then [] else []) else (if b < 143 then [] else [])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[a4,a3,a5,a1,p1,a6],[a4,a3,a5,a1,c8,a6]] else []) else (if b < 147 then [] else [[f7,a3,a5,a1,a2,a6]])) else (if b < 150 then (if b < 149 then [[a4,a3,a5,a1,a2,a15],[a3,a5,f6,a1,c8,a6]] else [[x6,a3,a5,a1,a2,a6]]) else (if b < 151 then [[a4,a3,a5,k8,a2,a6]] else []))) else (if b < 156 then (if b < 154 then (if b < 153 then [] else []) else (if b < 155 then [[a4,a3,z9,a1,a2,a6]] else [])) else (if b < 158 then (if b < 157 then [] else [[f7,a5,a1,c9,c8,a6]]) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [[a4,a5,v9,a1,a2,a6]] else [[a4,a3,a5,b3,c8,a6],[a4,a3,a5,j5,a2,a6],[a4,a3,a5,b2,c9,a6],[a4,a5,b3,b2,a2,a6]]) else (if b < 163 then [] else [])) else (if b < 166 then (if b < 165 then [[f7,a3,a5,b3,a2,a6],[a4,a3,a5,h5,a2,a6],[a4,a3,a5,a1,p4,a6]] else [[a3,a5,a1,w4,a2,a6]]) else (if b < 167 then [[f7,a3,f6,a1,c9,a6]] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else []) else (if b < 171 then [[x8,a3,a5,a1,a2,a6],[y0,a3,a5,a1,a2,a6],[a4,a3,a10,a1,a2,a6]] else [])) else (if b < 174 then (if b < 173 then [] else []) else (if b < 175 then [[z4,a3,a5,a1,a2,a6],[a3,a5,a1,a2,y6,a6]] else [[i9,a4,a3,a5,a2,a6],[y9,a3,a5,a1,a2,a6],[x2,a3,a5,a1,a2,a6],[a4,a3,a5,a1,o9,a6],[a4,a3,a5,a2,i4,a6]])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [] else [[a4,a3,a5,j6,a2,a6]]) else (if b < 179 then [] else [[y2,a3,a5,a1,a2,a6]])) else (if b < 182 then (if b < 181 then [[a4,a3,a5,a1,p5,a6]] else []) else (if b < 183 then [[a4,a3,a5,a1,p9,a6]] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [] else [[a3,a5,a1,c9,x1,a6]]) else (if b < 187 then [[a4,a3,a5,g7,a2,a6]] else [[a4,a3,a5,a1,p0,a6]])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [[n3,a4,a3,a5,a2,a6],[a4,a3,a5,i5,a2,a6]] else [[w3,a3,a5,b2,a2,a6],[a3,a5,a1,a2,x7,a6]])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [] else []) else (if b < 195 then [] else [[u6,a4,a5,a1,a2,a6],[a4,a3,a5,a1,r5,a6]])) else (if b < 198 then (if b < 197 then [[a4,a3,a5,i8,a2,a6]] else []) else (if b < 199 then [[r8,a4,a5,a1,c8,a6]] else []))) else (if b < 204 then (if b < 202 then (if b < 201 then [[x4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,t8,a6]] else []) else (if b < 203 then [[a4,a3,a5,a1,a2,a6],[a4,a3,a5,a2,n2,a6],[a3,a5,w9,a1,a2,a6]] else [[a4,a3,a5,j2,a2,a6]])) else (if b < 206 then (if b < 205 then [] else []) else (if b < 207 then [[a3,a5,f6,a1,a2,a6]] else [[a4,a3,a5,a1,q3,a6]])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [] else []) else (if b < 211 then [] else [])) else (if b < 214 then (if b < 213 then [[a4,a5,a1,c9,c8,a6]] else []) else (if b < 215 then [] else []))) else (if b < 220 then (if b < 218 then (if b < 217 then [[a4,a5,a1,a2,u5,a6],[a5,f6,a1,c9,c8,a6]] else []) else (if b < 219 then [[a4,a3,a5,a1,o8,a6]] else [[a4,a3,a5,b3,a2,a6],[a4,a3,a5,b2,c8,a6]])) else (if b < 222 then (if b < 221 then [] else []) else (if b < 223 then [[f7,a3,a5,b2,a2,a6]] else [[a3,a5,f6,b3,a2,a6]]))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [[f7,a3,f6,a1,c8,a6]] else []) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [] else [[a4,a5,b3,c9,c8,a6]]) else (if b < 231 then [] else []))) else (if b < 236 then (if b < 234 then (if b < 233 then [] else []) else (if b < 235 then [] else [])) else (if b < 238 then (if b < 237 then [] else []) else (if b < 239 then [] else [[a4,a3,a5,i1,a2,a6]])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [[a3,a5,w4,b2,a2,a6]] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [[a4,a3,a5,k0,a2,a6]] else []) else (if b < 247 then [] else []))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else []) else (if b < 251 then [] else [])) else (if b < 254 then (if b < 253 then [] else []) else (if b < 255 then [] else (if b < 256 then [] else [])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer6 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [[f5,a4,a3,a5,a1,a2,a6]] else []) else (if b < 3 then [] else [[a4,a3,a5,h0,a1,a2,a6],[a4,a3,a5,a1,a2,a6,s5],[a3,f0,f6,a1,a2,a6]])) else (if b < 6 then (if b < 5 then [[h9,a4,a3,a5,a1,a2,a6],[e3,a4,a3,a5,b2,a2,a6]] else []) else (if b < 7 then [] else []))) else (if b < 12 then (if b < 10 then (if b < 9 then [[a4,a3,c2,a5,b2,a2,a6]] else []) else (if b < 11 then [[c5,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 14 then (if b < 13 then [] else [[a4,a3,h1,a5,a1,a2,a6],[a4,a3,a5,a1,c9,c8,a6],[a4,a3,a5,a1,a2,g9,a6]]) else (if b < 15 then [[r6,a4,a3,a5,a1,a2,a6],[a4,a3,m8,a5,a1,a2,a6]] else [])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [[b9,a4,a3,a5,a1,a2,a6]] else []) else (if b < 19 then [] else [[d5,a4,a3,a5,a1,a2,a6],[e5,a4,a3,a5,a1,a2,a6]])) else (if b < 22 then (if b < 21 then [[a4,b4,a3,a5,a1,a2,a6],[a4,a3,a5,b2,a2,a6]] else [[k2,a4,a3,a5,a1,a2,a6],[a4,f1,a3,a5,a1,a2,a6]]) else (if b < 23 then [] else [[e5,a3,a5,f6,a1,a2,a6]]))) else (if b < 28 then (if b < 26 then (if b < 25 then [[a4,a3,a5,a1,a2,a6,r7],[a3,a5,f6,b2,a2,a6]] else [[f1,a3,a5,f6,a1,a2,a6],[f7,a3,f6,a1,a2,a6]]) else (if b < 27 then [[a4,a3,a5,a1,z5,a2,a6]] else [])) else (if b < 30 then (if b < 29 then [[o0,a4,a3,a5,a1,a2,a6]] else []) else (if b < 31 then [] else [[a4,a3,a5,a1,a2,a6,g4],[f7,a3,a5,a1,c9,a6]]))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [[e7,a4,a3,a5,a1,c9,a6]] else [[a4,a3,a5,a1,a2,v8,a6],[a4,a3,a5,a1,a2,a6,t9]]) else (if b < 35 then [[n4,a4,a3,a5,a1,a2,a6],[v6,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 38 then (if b < 37 then [] else []) else (if b < 39 then [[a4,f1,a3,a5,b3,a2,a6]] else [[p8,a4,a3,a5,a1,a2,a6]]))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else [[a4,a3,a5,b2,d9,a2,a6]]) else (if b < 43 then [[a4,a3,a5,u9,a1,a2,a6]] else [])) else (if b < 46 then (if b < 45 then [[a4,a3,g3,a5,a1,c9,a6]] else [[l9,a4,a3,a5,a1,a2,a6]]) else (if b < 47 then [[g5,a4,a3,a5,a1,a2,a6]] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [[a4,a3,t7,a5,a1,a2,a6]] else []) else (if b < 51 then [[m9,a4,a3,a5,a1,a2,a6]] else [[a4,a3,a5,a1,a2,p7,a6]])) else (if b < 54 then (if b < 53 then [] else [[a4,a5,a1,c8,a6,f2]]) else (if b < 55 then [[r9,a4,a3,a5,a1,a2,a6]] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [[a4,a3,a5,c1,a1,a2,a6]] else [[r8,a4,a3,a5,a1,a2,a6],[t4,a4,a3,a5,a1,a2,a6],[a4,e9,a3,a5,a1,a2,a6]]) else (if b < 59 then [[a4,a3,f0,a5,a1,a2,a6]] else [])) else (if b < 62 then (if b < 61 then [[h4,a4,a3,a5,a1,a2,a6]] else [[k1,a4,a3,a5,a1,a2,a6],[c7,a4,a3,a5,a1,a2,a6],[a3,f6,e8,a1,a2,a6]]) else (if b < 63 then [[a4,a3,a5,c3,a1,a2,a6]] else [[a4,a3,l2,a5,a1,a2,a6],[a4,a3,a5,a1,a2,k6,a6]])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [[o3,a4,a3,a5,a1,a2,a6]] else []) else (if b < 67 then [[a4,a3,a5,a1,s6,a2,a6]] else [[a4,a3,a5,a1,a2,a6,w0]])) else (if b < 70 then (if b < 69 then [[f3,a4,a5,a1,c8,a6]] else []) else (if b < 71 then [[e3,a4,a3,a5,a1,c9,a6],[a4,a3,a5,c6,a1,a2,a6]] else [[a4,a3,n7,a5,a1,a2,a6],[a4,a3,a5,a1,c9,a2,a6],[a4,a3,a5,a1,a2,d2,a6]]))) else (if b < 76 then (if b < 74 then (if b < 73 then [[k5,a4,a3,a5,a1,a2,a6]] else []) else (if b < 75 then [] else [[s2,a4,a3,a5,a1,a2,a6]])) else (if b < 78 then (if b < 77 then [[a4,a3,a5,j3,a1,a2,a6]] else []) else (if b < 79 then [[r1,a4,a3,a5,a1,a2,a6]] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [[f7,a4,a3,a5,a1,a2,a6]] else [[a4,a3,a5,f6,a1,c8,a6]]) else (if b < 83 then [] else [])) else (if b < 86 then (if b < 85 then [[u3,a4,a3,a5,a1,a2,a6],[m2,a4,a3,a5,a1,a2,a6],[f7,a3,a5,f6,a1,a2,a6]] else [[l3,a4,a3,a5,a1,a2,a6]]) else (if b < 87 then [[d4,a4,a3,a5,a1,a2,a6],[d0,a4,a3,a5,a1,c8,a6],[a4,a3,a5,a1,c9,a6]] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else [[f7,a3,a5,a1,c8,a6]]) else (if b < 91 then [[b5,a4,a3,a5,a1,a2,a6],[e7,a4,a3,a5,a1,c8,a6],[a3,a5,f6,a1,c9,a6]] else [])) else (if b < 94 then (if b < 93 then [] else [[e7,f7,a3,a5,a1,a2,a6]]) else (if b < 95 then [[a4,a3,a5,a1,a2,a6,t0]] else [[v5,a4,a3,a5,a1,a2,a6],[a4,b4,a3,a5,b2,a2,a6]]))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [[a4,f1,a3,a5,b2,a2,a6]] else [[v4,a4,a3,a5,a1,a2,a6]]) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [[w2,a4,a3,a5,a1,a2,a6]] else []) else (if b < 103 then [[a4,a3,g3,a5,a1,c8,a6]] else [[a4,a3,a5,b3,c9,a6]]))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else [[v0,a4,a3,a5,a1,a2,a6],[f7,a3,g3,a5,a1,a2,a6]]) else (if b < 107 then [] else [[a4,a3,a5,a1,c9,d9,a6]])) else (if b < 110 then (if b < 109 then [] else [[k7,a4,a3,a5,a1,a2,a6]]) else (if b < 111 then [] else [[a4,a3,a5,a1,u4,a2,a6],[a4,a3,a5,a1,a2,f4,a6]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else [[a4,a3,a5,a1,d7,a2,a6]]) else (if b < 115 then [[a4,a3,a5,a1,a2,a6,n9]] else [[a4,a3,a5,a1,a2,c0,a6]])) else (if b < 118 then (if b < 117 then [[v3,a4,a3,a5,a1,a2,a6],[a4,a3,a5,e8,a1,a2,a6]] else []) else (if b < 119 then [] else []))) else (if b < 124 then (if b < 122 then (if b < 121 then [[q7,a4,a3,a5,a1,a2,a6]] else [[m4,a4,a3,a5,a1,a2,a6]]) else (if b < 123 then [[n1,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 126 then (if b < 125 then [] else []) else (if b < 127 then [[f3,a4,a3,a5,a1,c8,a6],[v7,a4,a3,a5,a1,a2,a6]] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [[e3,a4,a3,a5,a1,c8,a6]] else [[f3,f7,a3,a5,a1,a2,a6],[a4,a3,d8,a5,a1,c8,a6],[a4,a3,a5,a1,a2,c8,a6]]) else (if b < 131 then [[a4,a3,a5,e2,a1,a6,e0]] else [[f7,e3,a3,a5,a1,a2,a6]])) else (if b < 134 then (if b < 133 then [] else [[a4,a3,z0,a5,a1,a2,a6]]) else (if b < 135 then [[z2,a4,a3,a5,a1,a2,a6],[a4,a3,s8,a5,a1,a2,a6],[a4,a3,a5,m3,a1,a2,a6],[a4,a3,a5,a1,a2,a6,l7]] else [[a4,a3,a5,a7,a1,a2,a6]]))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else []) else (if b < 139 then [[a4,l6,a3,a5,a1,a2,a6],[a4,a3,a5,a1,d3,a2,a6]] else [[r0,a4,a3,a5,a1,a2,a6],[a4,a3,a5,f6,a1,a2,a6]])) else (if b < 142 then (if b < 141 then [] else []) else (if b < 143 then [] else [[q2,a4,a3,a5,a1,a2,a6]])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[d0,a4,a3,a5,a1,a2,a6],[a4,a3,a5,b3,a1,a2,a6],[a4,a3,a5,a1,c8,a6]] else [[t1,a4,a3,a5,a1,a2,a6]]) else (if b < 147 then [] else [[a4,a3,a5,a1,a2,a6,g0]])) else (if b < 150 then (if b < 149 then [[e7,a4,a3,a5,a1,a2,a6],[a3,a5,f6,a1,c8,a6]] else []) else (if b < 151 then [[a4,l0,a3,a5,a1,a2,a6]] else [[e6,a4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,a2,a6,e0]]))) else (if b < 156 then (if b < 154 then (if b < 153 then [[e7,a3,a5,f6,a1,a2,a6]] else []) else (if b < 155 then [[v1,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 158 then (if b < 157 then [[h8,a4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,c8,g2,a6]] else []) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [[j8,a4,a3,a5,a1,a2,a6],[a4,a3,g3,a5,a1,a2,a6]] else [[j7,a4,a3,a5,a1,a2,a6],[a4,a3,a5,b3,c8,a6],[a4,a3,a5,b2,c9,a6],[a4,a5,b3,b2,a2,a6]]) else (if b < 163 then [[g1,a4,a3,a5,a1,a2,a6],[a4,f1,a3,a5,a1,c9,a6]] else [])) else (if b < 166 then (if b < 165 then [[u2,a4,a3,a5,a1,a2,a6],[p6,a4,a3,a5,a1,a2,a6],[a3,g3,a5,f6,a1,a2,a6]] else [[e7,a4,a3,a5,b3,a2,a6],[a4,a3,a5,a1,d9,c8,a6]]) else (if b < 167 then [[e1,a4,a3,a5,a1,a2,a6],[a4,a3,a5,e2,a1,a2,a6]] else [[l8,a4,a3,a5,a1,a2,a6]]))) else (if b < 172 then (if b < 170 then (if b < 169 then [[f7,a3,a5,a1,d9,a2,a6]] else [[a4,a3,a5,a1,a2,a6,f2]]) else (if b < 171 then [] else [])) else (if b < 174 then (if b < 173 then [[a4,a3,d8,a5,a1,d6,a6],[a4,a3,a5,a1,b6,a2,a6],[a4,a3,a5,a1,a2,d6,a6],[a4,a3,a5,a1,a2,a6,n0]] else []) else (if b < 175 then [] else [[f9,a4,a3,a5,a1,a2,a6],[a4,a3,i6,a5,a1,a2,a6]])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [] else [[a4,a3,g3,a5,b3,a2,a6]]) else (if b < 179 then [[a4,a3,c2,a5,a2,c0,a6]] else [[a4,a3,a5,a1,a2,a8,a6]])) else (if b < 182 then (if b < 181 then [] else []) else (if b < 183 then [[q1,a4,a3,a5,a1,a2,a6],[a4,a3,r2,a5,a1,a2,a6]] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [[o2,a4,a3,a5,a1,a2,a6],[f3,a4,a3,a5,a1,a2,a6]] else [[b1,a4,a3,a5,a1,a2,a6]]) else (if b < 187 then [[e3,a4,a3,a5,a1,a2,a6]] else [[a4,a3,d8,a5,a1,a2,a6]])) else (if b < 190 then (if b < 189 then [[f3,a3,a5,f6,a1,a2,a6]] else []) else (if b < 191 then [[e3,a3,a5,f6,a1,a2,a6],[a4,a3,c2,a5,a1,a2,a6]] else [[a4,a3,a5,a1,t2,a2,a6]])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [] else []) else (if b < 195 then [[a9,a4,a3,a5,a1,a2,a6]] else [[a4,a3,a5,c6,a2,a6,c4],[a4,a3,a5,a1,q6,a2,a6]])) else (if b < 198 then (if b < 197 then [[a4,a3,j0,a5,a1,a2,a6]] else [[l1,a4,a3,a5,a1,a2,a6]]) else (if b < 199 then [] else []))) else (if b < 204 then (if b < 202 then (if b < 201 then [] else [[a4,a3,o4,a5,a1,a2,a6],[a4,a3,a5,h7,a1,a2,a6]]) else (if b < 203 then [[a0,a4,a3,a5,a1,a2,a6],[b1,a4,a3,a5,b3,a2,a6],[e1,a4,a3,a5,a1,d9,a6],[e7,a4,e9,a5,a1,a2,a6],[e7,a4,a3,f0,a1,a2,a6],[f3,a4,f1,a5,a1,a2,a6],[g5,a4,a3,g3,a1,a2,a6],[e6,e3,a3,a5,a1,a2,a6],[c7,a4,a3,a5,a1,c9,a6],[a4,f1,a3,a5,a1,a2,f4],[a4,a3,g3,a5,a1,a2,g6],[a4,a3,a5,a1,b2,a2,a6],[a4,a3,a5,a1,a2,a6]] else [[e3,a4,a3,a5,b3,a2,a6]])) else (if b < 206 then (if b < 205 then [[u0,a4,a3,a5,a1,a2,a6]] else []) else (if b < 207 then [[a4,a3,f8,a5,a1,a2,a6],[a3,a5,f6,a1,a2,a6]] else [[q5,a4,a3,a5,a1,a2,a6]])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [] else [[r3,a4,a3,a5,a1,a2,a6],[a4,a3,e4,a5,a1,a2,a6]]) else (if b < 211 then [] else [[m7,a4,a3,a5,a1,a2,a6]])) else (if b < 214 then (if b < 213 then [[a4,a5,a1,c9,c8,a6]] else []) else (if b < 215 then [[i3,a4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,a2,g2,a6]] else []))) else (if b < 220 then (if b < 218 then (if b < 217 then [[a4,a3,a5,a1,s3,a2,a6]] else [[i0,a4,a3,a5,a1,a2,a6]]) else (if b < 219 then [] else [[a4,a3,a5,b3,b2,a2,a6],[a4,a3,a5,b2,c8,a6]])) else (if b < 222 then (if b < 221 then [[a4,f1,a3,a5,a1,c8,a6],[a4,a3,a5,a1,a2,a6,z1]] else []) else (if b < 223 then [[f7,a3,a5,b2,a2,a6]] else [[e7,a4,a3,a5,b2,a2,a6],[f7,f1,a3,a5,a1,a2,a6],[a4,a3,a5,a1,d9,a2,a6],[a3,a5,f6,b3,a2,a6]]))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [[p3,a4,a3,a5,a1,a2,a6]] else [[a4,a3,t3,a5,a1,a2,a6]]) else (if b < 227 then [[a3,a5,a1,a2,g2,a6,g0]] else [[j4,a4,a3,a5,a1,a2,a6],[a3,a5,f6,a1,d9,a2,a6]])) else (if b < 230 then (if b < 229 then [] else [[y7,a4,a3,a5,a1,a2,a6],[a4,a3,a5,i7,a1,a2,a6],[a4,a3,a5,a1,a2,g6,a6]]) else (if b < 231 then [[a4,a3,a5,a1,c8,a6,g4]] else []))) else (if b < 236 then (if b < 234 then (if b < 233 then [] else []) else (if b < 235 then [[u7,a4,a3,a5,a1,a2,a6],[s9,a4,a3,a5,a1,a2,a6]] else [[a4,a3,g3,a5,b2,a2,a6]])) else (if b < 238 then (if b < 237 then [] else []) else (if b < 239 then [[w1,a4,a3,a5,a1,a2,a6]] else [[a4,a3,a5,b7,a1,a2,a6]])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [[a4,a3,a5,b3,d9,a2,a6]] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [] else []) else (if b < 247 then [] else [[b8,a4,a3,a5,a1,a2,a6]]))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else [[s7,a4,a3,a5,a1,a2,a6]]) else (if b < 251 then [] else [[d1,a4,a3,a5,a1,a2,a6]])) else (if b < 254 then (if b < 253 then [[a4,a3,a5,a1,a2,a6,c4]] else []) else (if b < 255 then [[a4,a3,b0,a5,a1,a2,a6]] else (if b < 256 then [[s4,a4,a3,a5,a1,a2,a6]] else [])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer7 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [[f5,a4,a3,a5,a1,a2,a6]] else []) else (if b < 3 then [] else [])) else (if b < 6 then (if b < 5 then [] else []) else (if b < 7 then [] else []))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else []) else (if b < 11 then [[c5,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 14 then (if b < 13 then [] else []) else (if b < 15 then [] else [])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [[b9,a4,a3,a5,a1,a2,a6]] else []) else (if b < 19 then [] else [[d5,a4,a3,a5,a1,a2,a6],[e5,a4,a3,a5,a1,a2,a6]])) else (if b < 22 then (if b < 21 then [[a4,b4,a3,a5,a1,a2,a6],[a4,a3,a5,b2,a2,a6]] else [[a4,f1,a3,a5,a1,a2,a6]]) else (if b < 23 then [] else []))) else (if b < 28 then (if b < 26 then (if b < 25 then [] else []) else (if b < 27 then [] else [])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [] else [[a4,a3,a5,a1,a2,a6,g4]]))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [] else []) else (if b < 35 then [] else [])) else (if b < 38 then (if b < 37 then [] else []) else (if b < 39 then [] else []))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else []) else (if b < 43 then [] else [])) else (if b < 46 then (if b < 45 then [] else []) else (if b < 47 then [[g5,a4,a3,a5,a1,a2,a6]] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else []) else (if b < 51 then [] else [])) else (if b < 54 then (if b < 53 then [] else []) else (if b < 55 then [] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [[a4,a3,a5,c1,a1,a2,a6]] else [[a4,e9,a3,a5,a1,a2,a6]]) else (if b < 59 then [[a4,a3,f0,a5,a1,a2,a6]] else [])) else (if b < 62 then (if b < 61 then [] else [[c7,a4,a3,a5,a1,a2,a6]]) else (if b < 63 then [[a4,a3,a5,c3,a1,a2,a6]] else [])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else []) else (if b < 67 then [] else [])) else (if b < 70 then (if b < 69 then [] else []) else (if b < 71 then [[a4,a3,a5,c6,a1,a2,a6]] else [[a4,a3,a5,a1,c9,a2,a6],[a4,a3,a5,a1,a2,d2,a6]]))) else (if b < 76 then (if b < 74 then (if b < 73 then [] else []) else (if b < 75 then [] else [])) else (if b < 78 then (if b < 77 then [] else []) else (if b < 79 then [] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [[f7,a4,a3,a5,a1,a2,a6]] else []) else (if b < 83 then [] else [])) else (if b < 86 then (if b < 85 then [] else []) else (if b < 87 then [[d4,a4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,c9,a6]] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else []) else (if b < 91 then [[b5,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 94 then (if b < 93 then [] else []) else (if b < 95 then [] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else []) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [] else []) else (if b < 103 then [] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else []) else (if b < 107 then [] else [])) else (if b < 110 then (if b < 109 then [] else []) else (if b < 111 then [] else [[a4,a3,a5,a1,a2,f4,a6]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else [[a4,a3,a5,a1,d7,a2,a6]]) else (if b < 115 then [] else [[a4,a3,a5,a1,a2,c0,a6]])) else (if b < 118 then (if b < 117 then [[a4,a3,a5,e8,a1,a2,a6]] else []) else (if b < 119 then [] else []))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else []) else (if b < 123 then [] else [])) else (if b < 126 then (if b < 125 then [] else []) else (if b < 127 then [] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [] else [[a4,a3,a5,a1,a2,c8,a6]]) else (if b < 131 then [] else [])) else (if b < 134 then (if b < 133 then [] else []) else (if b < 135 then [] else [[a4,a3,a5,a7,a1,a2,a6]]))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else []) else (if b < 139 then [[a4,a3,a5,a1,d3,a2,a6]] else [[a4,a3,a5,f6,a1,a2,a6]])) else (if b < 142 then (if b < 141 then [] else []) else (if b < 143 then [] else [])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[d0,a4,a3,a5,a1,a2,a6],[a4,a3,a5,b3,a1,a2,a6],[a4,a3,a5,a1,c8,a6]] else []) else (if b < 147 then [] else [[a4,a3,a5,a1,a2,a6,g0],[f7,a3,a5,a1,a2,a6]])) else (if b < 150 then (if b < 149 then [[e7,a4,a3,a5,a1,a2,a6]] else []) else (if b < 151 then [] else [[e6,a4,a3,a5,a1,a2,a6],[a4,a3,a5,a1,a2,a6,e0]]))) else (if b < 156 then (if b < 154 then (if b < 153 then [] else []) else (if b < 155 then [] else [])) else (if b < 158 then (if b < 157 then [] else []) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [[a4,a3,g3,a5,a1,a2,a6]] else []) else (if b < 163 then [[g1,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 166 then (if b < 165 then [] else []) else (if b < 167 then [[e1,a4,a3,a5,a1,a2,a6],[a4,a3,a5,e2,a1,a2,a6]] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else [[a4,a3,a5,a1,a2,a6,f2]]) else (if b < 171 then [] else [])) else (if b < 174 then (if b < 173 then [[a4,a3,a5,a1,b6,a2,a6],[a4,a3,a5,a1,a2,d6,a6]] else []) else (if b < 175 then [] else [[f9,a4,a3,a5,a1,a2,a6]])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [] else []) else (if b < 179 then [] else [[a4,a3,a5,a1,a2,a8,a6]])) else (if b < 182 then (if b < 181 then [] else []) else (if b < 183 then [] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [[f3,a4,a3,a5,a1,a2,a6]] else [[b1,a4,a3,a5,a1,a2,a6]]) else (if b < 187 then [[e3,a4,a3,a5,a1,a2,a6]] else [[a4,a3,d8,a5,a1,a2,a6]])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [[a4,a3,c2,a5,a1,a2,a6]] else [])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [] else []) else (if b < 195 then [[a9,a4,a3,a5,a1,a2,a6]] else [])) else (if b < 198 then (if b < 197 then [] else []) else (if b < 199 then [] else []))) else (if b < 204 then (if b < 202 then (if b < 201 then [] else []) else (if b < 203 then [[a4,a3,a5,a1,b2,a2,a6]] else [])) else (if b < 206 then (if b < 205 then [] else []) else (if b < 207 then [[a4,a3,f8,a5,a1,a2,a6],[a3,a5,f6,a1,a2,a6]] else [])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [] else [[a4,a3,e4,a5,a1,a2,a6]]) else (if b < 211 then [] else [])) else (if b < 214 then (if b < 213 then [] else []) else (if b < 215 then [[a4,a3,a5,a1,a2,g2,a6]] else []))) else (if b < 220 then (if b < 218 then (if b < 217 then [] else []) else (if b < 219 then [] else [[a4,a3,a5,b3,a2,a6]])) else (if b < 222 then (if b < 221 then [] else []) else (if b < 223 then [] else [[a4,a3,a5,a1,d9,a2,a6]]))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [] else []) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [] else [[a4,a3,a5,a1,a2,g6,a6]]) else (if b < 231 then [] else []))) else (if b < 236 then (if b < 234 then (if b < 233 then [] else []) else (if b < 235 then [] else [])) else (if b < 238 then (if b < 237 then [] else []) else (if b < 239 then [] else [[a4,a3,a5,b7,a1,a2,a6]])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [] else []) else (if b < 247 then [] else [[b8,a4,a3,a5,a1,a2,a6]]))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else []) else (if b < 251 then [] else [[d1,a4,a3,a5,a1,a2,a6]])) else (if b < 254 then (if b < 253 then [[a4,a3,a5,a1,a2,a6,c4]] else []) else (if b < 255 then [[a4,a3,b0,a5,a1,a2,a6]] else (if b < 256 then [] else [])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer8 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [] else []) else (if b < 3 then [] else [])) else (if b < 6 then (if b < 5 then [] else []) else (if b < 7 then [] else []))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else []) else (if b < 11 then [] else [])) else (if b < 14 then (if b < 13 then [] else []) else (if b < 15 then [] else [])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [] else []) else (if b < 19 then [] else [])) else (if b < 22 then (if b < 21 then [] else []) else (if b < 23 then [] else []))) else (if b < 28 then (if b < 26 then (if b < 25 then [] else []) else (if b < 27 then [] else [])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [] else []))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [] else []) else (if b < 35 then [] else [])) else (if b < 38 then (if b < 37 then [] else []) else (if b < 39 then [] else []))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else []) else (if b < 43 then [] else [])) else (if b < 46 then (if b < 45 then [] else []) else (if b < 47 then [] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else []) else (if b < 51 then [] else [])) else (if b < 54 then (if b < 53 then [] else []) else (if b < 55 then [] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [] else []) else (if b < 59 then [] else [])) else (if b < 62 then (if b < 61 then [] else []) else (if b < 63 then [] else [])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else []) else (if b < 67 then [] else [])) else (if b < 70 then (if b < 69 then [] else []) else (if b < 71 then [] else []))) else (if b < 76 then (if b < 74 then (if b < 73 then [] else []) else (if b < 75 then [] else [])) else (if b < 78 then (if b < 77 then [] else []) else (if b < 79 then [] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [] else []) else (if b < 83 then [] else [])) else (if b < 86 then (if b < 85 then [] else []) else (if b < 87 then [] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else []) else (if b < 91 then [] else [])) else (if b < 94 then (if b < 93 then [] else []) else (if b < 95 then [] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else []) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [] else []) else (if b < 103 then [] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else []) else (if b < 107 then [] else [])) else (if b < 110 then (if b < 109 then [] else []) else (if b < 111 then [] else [])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else []) else (if b < 115 then [] else [])) else (if b < 118 then (if b < 117 then [] else []) else (if b < 119 then [] else []))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else []) else (if b < 123 then [] else [])) else (if b < 126 then (if b < 125 then [] else []) else (if b < 127 then [] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [] else []) else (if b < 131 then [] else [])) else (if b < 134 then (if b < 133 then [] else []) else (if b < 135 then [] else []))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else []) else (if b < 139 then [] else [])) else (if b < 142 then (if b < 141 then [] else []) else (if b < 143 then [] else [])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [] else []) else (if b < 147 then [] else [])) else (if b < 150 then (if b < 149 then [] else []) else (if b < 151 then [] else []))) else (if b < 156 then (if b < 154 then (if b < 153 then [] else []) else (if b < 155 then [] else [])) else (if b < 158 then (if b < 157 then [] else []) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [] else []) else (if b < 163 then [] else [])) else (if b < 166 then (if b < 165 then [] else []) else (if b < 167 then [] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else []) else (if b < 171 then [] else [])) else (if b < 174 then (if b < 173 then [] else []) else (if b < 175 then [] else [])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [] else []) else (if b < 179 then [] else [])) else (if b < 182 then (if b < 181 then [] else []) else (if b < 183 then [] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [] else []) else (if b < 187 then [] else [])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [] else [])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [] else []) else (if b < 195 then [] else [])) else (if b < 198 then (if b < 197 then [] else []) else (if b < 199 then [] else []))) else (if b < 204 then (if b < 202 then (if b < 201 then [] else []) else (if b < 203 then [] else [])) else (if b < 206 then (if b < 205 then [] else []) else (if b < 207 then [] else [])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [] else []) else (if b < 211 then [] else [])) else (if b < 214 then (if b < 213 then [] else []) else (if b < 215 then [] else []))) else (if b < 220 then (if b < 218 then (if b < 217 then [] else []) else (if b < 219 then [] else [])) else (if b < 222 then (if b < 221 then [] else []) else (if b < 223 then [] else []))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [] else []) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [] else []) else (if b < 231 then [] else []))) else (if b < 236 then (if b < 234 then (if b < 233 then [] else []) else (if b < 235 then [] else [])) else (if b < 238 then (if b < 237 then [] else []) else (if b < 239 then [] else [])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [] else []) else (if b < 247 then [] else []))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else []) else (if b < 251 then [] else [])) else (if b < 254 then (if b < 253 then [] else []) else (if b < 255 then [] else (if b < 256 then [] else [])))))))))
def table (k : Nat) (b : Fin 257) : List (List W) := if k=4 then layer4 b.val else if k=5 then layer5 b.val else if k=6 then layer6 b.val else if k=7 then layer7 b.val else if k=8 then layer8 b.val else []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_6 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*6) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_19 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*19) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_20 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*20) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_27 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*27) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_33 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*33) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_34 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_38 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*38) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_45 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*45) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_46 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*46) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_53 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*53) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_60 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*60) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_63 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*63) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_70 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*70) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_72 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*72) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_74 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*74) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_89 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*89) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_93 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*93) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_94 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_97 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*97) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_100 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_102 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*102) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_113 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_114 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*114) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_117 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*117) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_119 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*119) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_122 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*122) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_126 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_132 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*132) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_133 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*133) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_134 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*134) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_137 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*137) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_141 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*141) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_143 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*143) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_151 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*151) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_170 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*170) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_176 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*176) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_179 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_183 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*183) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_188 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*188) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_190 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*190) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_195 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_196 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*196) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_199 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*199) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_206 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*206) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_209 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*209) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_219 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_224 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*224) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_231 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*231) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_244 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*244) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_250 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*250) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_256 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*256) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_2 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_3 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*3) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_4 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*4) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_7 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*7) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_14 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*14) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_17 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*17) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_18 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*18) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_20 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*20) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_21 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_24 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_25 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*25) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_26 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*26) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_27 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*27) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_31 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*31) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_34 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_35 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*35) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_36 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*36) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_38 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*38) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_42 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*42) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_43 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*43) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_44 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*44) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_45 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*45) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_48 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*48) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_50 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*50) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_53 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*53) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_59 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*59) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_61 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*61) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_62 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_63 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*63) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_66 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*66) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_68 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*68) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_70 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*70) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_71 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*71) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_72 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*72) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_73 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*73) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_74 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*74) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_75 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*75) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_77 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*77) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_83 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*83) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_84 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*84) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_86 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_89 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*89) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_90 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*90) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_93 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*93) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_94 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_100 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_102 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*102) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_103 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*103) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_104 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*104) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_106 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*106) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_108 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*108) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_111 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_113 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_116 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*116) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_119 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*119) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_126 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_133 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*133) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_134 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*134) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_137 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*137) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_138 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_139 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*139) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_144 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_147 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*147) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_148 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_149 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*149) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_150 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*150) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_154 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*154) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_157 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*157) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_160 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*160) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_161 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*161) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_164 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*164) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_165 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*165) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_166 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*166) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_170 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*170) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_174 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*174) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_175 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*175) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_177 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*177) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_179 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_180 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*180) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_182 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*182) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_185 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_186 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_187 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*187) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_190 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*190) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_191 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*191) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_195 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_196 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*196) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_198 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*198) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_200 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*200) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_202 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_203 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*203) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_206 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*206) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_207 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*207) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_212 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*212) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_216 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*216) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_218 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*218) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_219 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_222 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*222) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_223 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*223) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_224 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*224) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_229 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*229) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_239 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*239) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_240 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*240) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_244 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*244) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_0 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_3 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*3) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_4 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*4) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_8 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_10 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*10) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_13 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*13) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_14 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*14) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_16 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*16) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_19 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*19) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_20 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*20) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_21 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_23 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*23) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_24 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_25 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*25) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_26 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*26) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_28 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*28) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_31 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*31) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_32 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*32) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_33 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*33) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_34 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_38 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*38) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_39 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*39) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_41 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*41) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_42 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*42) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_44 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*44) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_45 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*45) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_46 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*46) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_48 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*48) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_50 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*50) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_51 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*51) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_53 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*53) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_54 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*54) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_56 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*56) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_57 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*57) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_58 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*58) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_60 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*60) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_61 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*61) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_62 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_63 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*63) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_64 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*64) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_66 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*66) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_67 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*67) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_68 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*68) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_70 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*70) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_71 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*71) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_72 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*72) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_75 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*75) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_76 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*76) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_78 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*78) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_80 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*80) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_81 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*81) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_84 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*84) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_85 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*85) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_86 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_89 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*89) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_90 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*90) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_93 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*93) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_94 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_95 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*95) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_96 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*96) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_97 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*97) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_100 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_102 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*102) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_103 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*103) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_105 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*105) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_107 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*107) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_109 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*109) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_111 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_113 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_114 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*114) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_115 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*115) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_116 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*116) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_120 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*120) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_121 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*121) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_122 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*122) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_126 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_128 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*128) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_129 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*129) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_130 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*130) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_131 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*131) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_133 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*133) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_134 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*134) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_135 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*135) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_138 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_139 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*139) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_143 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*143) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_144 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_145 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*145) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_147 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*147) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_148 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_150 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*150) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_151 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*151) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_152 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*152) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_154 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*154) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_156 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*156) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_160 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*160) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_161 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*161) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_162 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*162) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_164 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*164) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_165 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*165) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_166 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*166) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_167 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*167) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_168 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*168) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_169 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*169) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_172 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*172) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_175 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*175) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_177 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*177) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_178 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*178) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_179 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_182 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*182) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_184 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*184) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_185 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_186 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_187 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*187) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_188 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*188) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_190 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*190) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_191 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*191) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_194 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*194) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_195 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_196 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*196) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_197 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*197) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_201 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*201) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_202 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_203 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*203) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_204 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*204) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_206 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*206) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_207 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*207) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_209 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*209) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_211 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*211) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_212 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*212) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_214 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*214) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_216 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*216) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_217 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*217) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_219 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_220 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*220) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_222 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*222) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_223 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*223) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_224 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*224) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_225 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*225) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_226 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*226) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_227 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*227) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_229 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*229) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_230 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*230) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_234 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*234) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_235 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*235) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_238 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*238) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_239 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*239) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_240 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*240) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_247 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*247) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_249 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*249) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_251 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*251) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_252 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*252) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_254 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*254) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_255 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*255) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_10 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*10) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_16 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*16) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_19 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*19) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_20 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*20) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_21 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_31 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*31) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_46 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*46) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_56 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*56) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_57 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*57) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_58 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*58) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_61 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*61) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_62 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_70 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*70) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_71 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*71) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_80 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*80) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_86 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_90 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*90) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_111 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_113 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_115 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*115) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_116 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*116) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_129 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*129) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_135 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*135) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_138 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_139 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*139) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_144 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_147 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*147) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_148 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_151 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*151) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_160 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*160) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_162 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*162) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_166 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*166) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_169 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*169) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_172 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*172) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_175 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*175) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_179 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_184 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*184) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_185 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_186 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_187 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*187) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_190 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*190) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_194 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*194) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_202 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_206 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*206) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_209 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*209) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_214 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*214) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_219 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_223 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*223) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_229 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*229) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_239 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*239) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_247 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*247) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_251 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*251) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_252 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*252) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_254 : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*254) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem valid : PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.Valid table := by
  intro k b ws mem
  by_cases eq4 : k=4
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 4 (1*q.val) = true := by
      intro q
      fin_cases q
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_6
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_19
      · exact checked4_20
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_27
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_33
      · exact checked4_34
      · rfl
      · rfl
      · rfl
      · exact checked4_38
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_45
      · exact checked4_46
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_53
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_60
      · rfl
      · rfl
      · exact checked4_63
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_70
      · rfl
      · exact checked4_72
      · rfl
      · exact checked4_74
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_89
      · rfl
      · rfl
      · rfl
      · exact checked4_93
      · exact checked4_94
      · rfl
      · rfl
      · exact checked4_97
      · rfl
      · rfl
      · exact checked4_100
      · rfl
      · exact checked4_102
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_113
      · exact checked4_114
      · rfl
      · rfl
      · exact checked4_117
      · rfl
      · exact checked4_119
      · rfl
      · rfl
      · exact checked4_122
      · rfl
      · rfl
      · rfl
      · exact checked4_126
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_132
      · exact checked4_133
      · exact checked4_134
      · rfl
      · rfl
      · exact checked4_137
      · rfl
      · rfl
      · rfl
      · exact checked4_141
      · rfl
      · exact checked4_143
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_151
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_170
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_176
      · rfl
      · rfl
      · exact checked4_179
      · rfl
      · rfl
      · rfl
      · exact checked4_183
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_188
      · rfl
      · exact checked4_190
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_195
      · exact checked4_196
      · rfl
      · rfl
      · exact checked4_199
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_206
      · rfl
      · rfl
      · exact checked4_209
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_219
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_224
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_231
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_244
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_250
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked4_256
    exact PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.block_sound table 4 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq5 : k=5
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 5 (1*q.val) = true := by
      intro q
      fin_cases q
      · rfl
      · rfl
      · exact checked5_2
      · exact checked5_3
      · exact checked5_4
      · rfl
      · rfl
      · exact checked5_7
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_14
      · rfl
      · rfl
      · exact checked5_17
      · exact checked5_18
      · rfl
      · exact checked5_20
      · exact checked5_21
      · rfl
      · rfl
      · exact checked5_24
      · exact checked5_25
      · exact checked5_26
      · exact checked5_27
      · rfl
      · rfl
      · rfl
      · exact checked5_31
      · rfl
      · rfl
      · exact checked5_34
      · exact checked5_35
      · exact checked5_36
      · rfl
      · exact checked5_38
      · rfl
      · rfl
      · rfl
      · exact checked5_42
      · exact checked5_43
      · exact checked5_44
      · exact checked5_45
      · rfl
      · rfl
      · exact checked5_48
      · rfl
      · exact checked5_50
      · rfl
      · rfl
      · exact checked5_53
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_59
      · rfl
      · exact checked5_61
      · exact checked5_62
      · exact checked5_63
      · rfl
      · rfl
      · exact checked5_66
      · rfl
      · exact checked5_68
      · rfl
      · exact checked5_70
      · exact checked5_71
      · exact checked5_72
      · exact checked5_73
      · exact checked5_74
      · exact checked5_75
      · rfl
      · exact checked5_77
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_83
      · exact checked5_84
      · rfl
      · exact checked5_86
      · rfl
      · rfl
      · exact checked5_89
      · exact checked5_90
      · rfl
      · rfl
      · exact checked5_93
      · exact checked5_94
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_100
      · rfl
      · exact checked5_102
      · exact checked5_103
      · exact checked5_104
      · rfl
      · exact checked5_106
      · rfl
      · exact checked5_108
      · rfl
      · rfl
      · exact checked5_111
      · rfl
      · exact checked5_113
      · rfl
      · rfl
      · exact checked5_116
      · rfl
      · rfl
      · exact checked5_119
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_126
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_133
      · exact checked5_134
      · rfl
      · rfl
      · exact checked5_137
      · exact checked5_138
      · exact checked5_139
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_144
      · rfl
      · rfl
      · exact checked5_147
      · exact checked5_148
      · exact checked5_149
      · exact checked5_150
      · rfl
      · rfl
      · rfl
      · exact checked5_154
      · rfl
      · rfl
      · exact checked5_157
      · rfl
      · rfl
      · exact checked5_160
      · exact checked5_161
      · rfl
      · rfl
      · exact checked5_164
      · exact checked5_165
      · exact checked5_166
      · rfl
      · rfl
      · rfl
      · exact checked5_170
      · rfl
      · rfl
      · rfl
      · exact checked5_174
      · exact checked5_175
      · rfl
      · exact checked5_177
      · rfl
      · exact checked5_179
      · exact checked5_180
      · rfl
      · exact checked5_182
      · rfl
      · rfl
      · exact checked5_185
      · exact checked5_186
      · exact checked5_187
      · rfl
      · rfl
      · exact checked5_190
      · exact checked5_191
      · rfl
      · rfl
      · rfl
      · exact checked5_195
      · exact checked5_196
      · rfl
      · exact checked5_198
      · rfl
      · exact checked5_200
      · rfl
      · exact checked5_202
      · exact checked5_203
      · rfl
      · rfl
      · exact checked5_206
      · exact checked5_207
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_212
      · rfl
      · rfl
      · rfl
      · exact checked5_216
      · rfl
      · exact checked5_218
      · exact checked5_219
      · rfl
      · rfl
      · exact checked5_222
      · exact checked5_223
      · exact checked5_224
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_229
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_239
      · exact checked5_240
      · rfl
      · rfl
      · rfl
      · exact checked5_244
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    exact PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.block_sound table 5 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq6 : k=6
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 6 (1*q.val) = true := by
      intro q
      fin_cases q
      · exact checked6_0
      · rfl
      · rfl
      · exact checked6_3
      · exact checked6_4
      · rfl
      · rfl
      · rfl
      · exact checked6_8
      · rfl
      · exact checked6_10
      · rfl
      · rfl
      · exact checked6_13
      · exact checked6_14
      · rfl
      · exact checked6_16
      · rfl
      · rfl
      · exact checked6_19
      · exact checked6_20
      · exact checked6_21
      · rfl
      · exact checked6_23
      · exact checked6_24
      · exact checked6_25
      · exact checked6_26
      · rfl
      · exact checked6_28
      · rfl
      · rfl
      · exact checked6_31
      · exact checked6_32
      · exact checked6_33
      · exact checked6_34
      · rfl
      · rfl
      · rfl
      · exact checked6_38
      · exact checked6_39
      · rfl
      · exact checked6_41
      · exact checked6_42
      · rfl
      · exact checked6_44
      · exact checked6_45
      · exact checked6_46
      · rfl
      · exact checked6_48
      · rfl
      · exact checked6_50
      · exact checked6_51
      · rfl
      · exact checked6_53
      · exact checked6_54
      · rfl
      · exact checked6_56
      · exact checked6_57
      · exact checked6_58
      · rfl
      · exact checked6_60
      · exact checked6_61
      · exact checked6_62
      · exact checked6_63
      · exact checked6_64
      · rfl
      · exact checked6_66
      · exact checked6_67
      · exact checked6_68
      · rfl
      · exact checked6_70
      · exact checked6_71
      · exact checked6_72
      · rfl
      · rfl
      · exact checked6_75
      · exact checked6_76
      · rfl
      · exact checked6_78
      · rfl
      · exact checked6_80
      · exact checked6_81
      · rfl
      · rfl
      · exact checked6_84
      · exact checked6_85
      · exact checked6_86
      · rfl
      · rfl
      · exact checked6_89
      · exact checked6_90
      · rfl
      · rfl
      · exact checked6_93
      · exact checked6_94
      · exact checked6_95
      · exact checked6_96
      · exact checked6_97
      · rfl
      · rfl
      · exact checked6_100
      · rfl
      · exact checked6_102
      · exact checked6_103
      · rfl
      · exact checked6_105
      · rfl
      · exact checked6_107
      · rfl
      · exact checked6_109
      · rfl
      · exact checked6_111
      · rfl
      · exact checked6_113
      · exact checked6_114
      · exact checked6_115
      · exact checked6_116
      · rfl
      · rfl
      · rfl
      · exact checked6_120
      · exact checked6_121
      · exact checked6_122
      · rfl
      · rfl
      · rfl
      · exact checked6_126
      · rfl
      · exact checked6_128
      · exact checked6_129
      · exact checked6_130
      · exact checked6_131
      · rfl
      · exact checked6_133
      · exact checked6_134
      · exact checked6_135
      · rfl
      · rfl
      · exact checked6_138
      · exact checked6_139
      · rfl
      · rfl
      · rfl
      · exact checked6_143
      · exact checked6_144
      · exact checked6_145
      · rfl
      · exact checked6_147
      · exact checked6_148
      · rfl
      · exact checked6_150
      · exact checked6_151
      · exact checked6_152
      · rfl
      · exact checked6_154
      · rfl
      · exact checked6_156
      · rfl
      · rfl
      · rfl
      · exact checked6_160
      · exact checked6_161
      · exact checked6_162
      · rfl
      · exact checked6_164
      · exact checked6_165
      · exact checked6_166
      · exact checked6_167
      · exact checked6_168
      · exact checked6_169
      · rfl
      · rfl
      · exact checked6_172
      · rfl
      · rfl
      · exact checked6_175
      · rfl
      · exact checked6_177
      · exact checked6_178
      · exact checked6_179
      · rfl
      · rfl
      · exact checked6_182
      · rfl
      · exact checked6_184
      · exact checked6_185
      · exact checked6_186
      · exact checked6_187
      · exact checked6_188
      · rfl
      · exact checked6_190
      · exact checked6_191
      · rfl
      · rfl
      · exact checked6_194
      · exact checked6_195
      · exact checked6_196
      · exact checked6_197
      · rfl
      · rfl
      · rfl
      · exact checked6_201
      · exact checked6_202
      · exact checked6_203
      · exact checked6_204
      · rfl
      · exact checked6_206
      · exact checked6_207
      · rfl
      · exact checked6_209
      · rfl
      · exact checked6_211
      · exact checked6_212
      · rfl
      · exact checked6_214
      · rfl
      · exact checked6_216
      · exact checked6_217
      · rfl
      · exact checked6_219
      · exact checked6_220
      · rfl
      · exact checked6_222
      · exact checked6_223
      · exact checked6_224
      · exact checked6_225
      · exact checked6_226
      · exact checked6_227
      · rfl
      · exact checked6_229
      · exact checked6_230
      · rfl
      · rfl
      · rfl
      · exact checked6_234
      · exact checked6_235
      · rfl
      · rfl
      · exact checked6_238
      · exact checked6_239
      · exact checked6_240
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_247
      · rfl
      · exact checked6_249
      · rfl
      · exact checked6_251
      · exact checked6_252
      · rfl
      · exact checked6_254
      · exact checked6_255
      · rfl
    exact PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.block_sound table 6 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq7 : k=7
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 7 (1*q.val) = true := by
      intro q
      fin_cases q
      · exact checked7_0
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_10
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_16
      · rfl
      · rfl
      · exact checked7_19
      · exact checked7_20
      · exact checked7_21
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_31
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_46
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_56
      · exact checked7_57
      · exact checked7_58
      · rfl
      · rfl
      · exact checked7_61
      · exact checked7_62
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_70
      · exact checked7_71
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_80
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_86
      · rfl
      · rfl
      · rfl
      · exact checked7_90
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_111
      · rfl
      · exact checked7_113
      · rfl
      · exact checked7_115
      · exact checked7_116
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_129
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_135
      · rfl
      · rfl
      · exact checked7_138
      · exact checked7_139
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_144
      · rfl
      · rfl
      · exact checked7_147
      · exact checked7_148
      · rfl
      · rfl
      · exact checked7_151
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_160
      · rfl
      · exact checked7_162
      · rfl
      · rfl
      · rfl
      · exact checked7_166
      · rfl
      · rfl
      · exact checked7_169
      · rfl
      · rfl
      · exact checked7_172
      · rfl
      · rfl
      · exact checked7_175
      · rfl
      · rfl
      · rfl
      · exact checked7_179
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_184
      · exact checked7_185
      · exact checked7_186
      · exact checked7_187
      · rfl
      · rfl
      · exact checked7_190
      · rfl
      · rfl
      · rfl
      · exact checked7_194
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_202
      · rfl
      · rfl
      · rfl
      · exact checked7_206
      · rfl
      · rfl
      · exact checked7_209
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_214
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_219
      · rfl
      · rfl
      · rfl
      · exact checked7_223
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_229
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_239
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked7_247
      · rfl
      · rfl
      · rfl
      · exact checked7_251
      · exact checked7_252
      · rfl
      · exact checked7_254
      · rfl
      · rfl
    exact PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.block_sound table 7 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq8 : k=8
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.blockValid table 8 (1*q.val) = true := by
      intro q
      fin_cases q
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    exact PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.block_sound table 8 b ws (by simpa only [Nat.div_one] using blocks b) mem
  simp [table,eq4,eq5,eq6,eq7,eq8] at mem
def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 9) && (cuts ws == -1) && PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.run table 8 (9-ws.length) ws
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 8 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 8 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have yes := PEqualNP.Outside.V_meta_111951__k11_aux.FSearch.complete table valid hg 8 ws (9-ws.length) hnd (by omega) hl'
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),by
    simp [sz,cuts_full hg hl',yes]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by decide +kernel
namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18446742961195118592 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binary_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    8 < binaryCost gs := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  obtain ⟨t, ht, run⟩ := compile_pos gs o hg adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps t a samples.toFinset) :
      build basicOps t b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete ht samples (by decide +kernel) (lift low run)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 9 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := binary_lower C.gates C.output fan computes
  have le : binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  omega

end PEqualNP.Outside.V_meta_111951__k11_aux.Free

namespace PEqualNP.Outside.V_meta_111951__k11_aux.Positive

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  try tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => if ws.Nodup then (ws == [goal] || ws == [~~~goal]) else false
  | k + 1, extra, ws => if ws.Nodup then
      (ws == [goal] || ws == [~~~goal]) ||
      (pairs ws).any (fun (a,b,r) => dispatch extra (optimized k) a b r)
    else false

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, if_pos hn, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl (.inl rfl)
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl (.inl rfl)
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases eq : x = y
  · subst y; rw [BitVec.and_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x &&& y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change reachable av (BitVec.allOnes 256 ||| y)
    rw [BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl oldx
  · change reachable av (x ||| BitVec.allOnes 256)
    rw [BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases eq : x = y
  · subst y; rw [BitVec.or_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x ||| y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) (hn : g.op ≠ .not) : reachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change op ≠ .not at hn
  have kinds : op = .and ∨ op = .or := by
    rcases hop with h | h | h
    exact Or.inl h
    exact Or.inr h
    exact False.elim (hn h)
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases kinds with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (hn : ∀ g ∈ gs, g.op ≠ .not)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|mem
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (fun t ht => hn t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp)) (hn g (by simp))
    change build basicOps goal (gs.length+1) av
    rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩
end PEqualNP.Outside.V_meta_111951__k11_aux.Positive

namespace PEqualNP.Outside.V_meta_111951__k11_aux.PSearch
open PEqualNP.Outside.V_meta_111951__k11_aux.Positive

def dispatchFast (extra : Nat) (next : Nat → List W → Bool) (a b : W) (r : List W) : Bool :=
  PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits (cuts r) fun base =>
    (ops a b).any fun w =>
      PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits w fun u =>
        PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits (sep u ||| base) fun v =>
          ((v == -1) && next extra (u :: r)) ||
          ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (u :: a :: r)) ||
            ((v ||| sep b == -1) && next (extra - 1) (u :: b :: r)))) ||
          ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (u :: a :: b :: r))

theorem dispatchFast_eq (extra : Nat) (next : Nat → List W → Bool) (a b : W) (r : List W) :
    dispatchFast extra next a b r = dispatch extra next a b r := by
  simp only [dispatchFast, PEqualNP.Outside.V_meta_111951__k11_aux.Forced.forceBits_eq, dispatch]

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatchFast extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps g k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, dispatchFast_eq, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def fingerprint (ws : List W) : Fin 257 :=
  ⟨(ws.foldl (fun n w => n + w.toNat) 0) % 257, Nat.mod_lt _ (by decide)⟩

def key (k : Nat) (ws : List W) : Fin 257 :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then fingerprint ws else 0

def canonical (ws : List W) : List W :=
  List.insertionSort (fun a b => a.toNat ≤ b.toNat) ws

theorem canonical_perm (ws : List W) : (canonical ws).Perm ws :=
  List.perm_insertionSort _ ws

theorem canonical_set (ws : List W) : (canonical ws).toFinset=ws.toFinset := by
  ext x
  simpa only [List.mem_toFinset] using ((canonical_perm ws).mem_iff (a := x))

def normalized (k : Nat) (ws : List W) : List W :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then canonical ws else ws

theorem normalized_set (k : Nat) (ws : List W) : (normalized k ws).toFinset=ws.toFinset := by
  unfold normalized
  split
  · exact canonical_set ws
  · rfl

def raw (table : Nat → Fin 257 → List (List W)) : Nat → Nat → List W → Bool
  | 0, _, ws => ws == [goal] || ws == [~~~goal]
  | k+1, extra, ws => probe (fun e w =>
      if w.Nodup then
        let target := normalized k w
        if (table k (key k w)).any (fun v => v == target) then false else raw table k e w
      else false) extra ws

def run (table : Nat → Fin 257 → List (List W)) (k extra : Nat) (ws : List W) : Bool :=
  if ws.Nodup then
    let target := normalized k ws
    if (table k (key k ws)).any (fun v => v == target) then false else raw table k extra ws
  else false

def validNode (table : Nat → Fin 257 → List (List W)) (k : Nat) (ws : List W) : Bool :=
  decide ws.Nodup && decide (ws.length ≤ k+1) && (raw table k (k+1-ws.length) ws == false)

def Valid (table : Nat → Fin 257 → List (List W)) : Prop :=
  ∀ k b ws, ws ∈ table k b → validNode table k ws = true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem complete (table : Nat → Fin 257 → List (List W)) (valid : Valid table)
    {g : W} (hg : g = goal ∨ g = ~~~goal) (n : Nat) :
    ∀ (ws : List W) (extra : Nat), ws.Nodup → extra+ws.length=n+1 →
      live basicOps g n ws.toFinset → run table n extra ws = true := by
  induction n with
  | zero =>
    intro ws extra hn room h
    have rawYes (v : List W) (hv : v.Nodup) (he : live basicOps g 0 v.toFinset) :
        raw table 0 extra v = true := by
      rcases hg with rfl | rfl <;> simp [raw, hv, singleton_list hv he]
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid 0 _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized 0 ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g 0 v.toFinset := by rw [same]; exact h
      have yes := rawYes v val.1.1 liveV
      have yes' : raw table 0 (1-v.length) v = true := by
        simpa only [raw] using yes
      rw [val.2] at yes'
      contradiction
    · exact rawYes ws hn h
  | succ k ih =>
    intro ws extra hn room h
    have rawYes (v : List W) (e : Nat) (hv : v.Nodup) (hr : e+v.length=k+2)
        (he : live basicOps g (k+1) v.toFinset) : raw table (k+1) e v = true := by
      rw [raw]
      apply probe_complete hg v _ hv hr he
      intro w e hnd room h
      exact ih w e hnd room h
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid (k+1) _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized (k+1) ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g (k+1) v.toFinset := by rw [same]; exact h
      have yes := rawYes v (k+2-v.length) val.1.1 (by omega) liveV
      rw [val.2] at yes
      contradiction
    · exact rawYes ws extra hn room h

def blockValid (table : Nat → Fin 257 → List (List W)) (k start : Nat) : Bool :=
  (List.finRange 1).all fun i =>
    if h : start+i.val < 257 then
      (table k ⟨start+i.val,h⟩).all (validNode table k)
    else true

theorem block_sound (table : Nat → Fin 257 → List (List W)) (k : Nat)
    (b : Fin 257) (ws : List W)
    (checked : blockValid table k (1*(b.val/1)) = true) (mem : ws ∈ table k b) :
    validNode table k ws = true := by
  let i : Fin 1 := ⟨b.val % 1,Nat.mod_lt _ (by decide)⟩
  have eq : 1*(b.val/1)+i.val=b.val := by dsimp [i]; omega
  have small : 1*(b.val/1)+i.val<257 := by rw [eq]; exact b.isLt
  have item := List.all_eq_true.mp checked i (by simp)
  simp only [dif_pos small] at item
  have same : (⟨1*(b.val/1)+i.val,small⟩ : Fin 257) = b := Fin.ext eq
  rw [same] at item
  exact List.all_eq_true.mp item ws mem

end PEqualNP.Outside.V_meta_111951__k11_aux.PSearch

namespace PEqualNP.Outside.V_meta_111951__k11_aux.PositiveFloor
open PEqualNP.Outside.V_meta_111951__k11_aux.Positive
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(0xffffffe28f8cd204#64 ++ 0x8ad263908007db63#64 ++ 0xffffffe61f9cf066#64 ++ 0x9af2f7b88d07c963#64: BitVec 256),
(0xfffffffaa36f0312#64 ++ 0xb940ae5981e6e2d1#64 ++ 0xffffffe0a7ff0342#64 ++ 0xb54ce8d921b6a251#64: BitVec 256),
(0x0000000d08b77ce2#64 ++ 0x763dd0ce24af8c16#64 ++ 0x00000000001ff813#64 ++ 0x1424709800270404#64: BitVec 256),
(0x00000008f4e99068#64 ++ 0x2267810a219cf5e2#64 ++ 0x00000018c7e00668#64 ++ 0x22538942b398f1c2#64: BitVec 256),
(0x00000003d90c0b0f#64 ++ 0xa49812f4de31635a#64 ++ 0x00000000f8000384#64 ++ 0x221a0265c6906312#64: BitVec 256),
(0xfffffff47652e59d#64 ++ 0x59c26d215b5a39ad#64 ++ 0x0000001f00000408#64 ++ 0x48800402184818a8#64: BitVec 256)]

def a0 : W := 0
def a1 : W := (0xffffffe28f8cd204#64 ++ 0x8ad263908007db63#64 ++ 0xffffffe61f9cf066#64 ++ 0x9af2f7b88d07c963#64: BitVec 256)
def a2 : W := (0xfffffffaa36f0312#64 ++ 0xb940ae5981e6e2d1#64 ++ 0xffffffe0a7ff0342#64 ++ 0xb54ce8d921b6a251#64: BitVec 256)
def a3 : W := (0x0000000d08b77ce2#64 ++ 0x763dd0ce24af8c16#64 ++ 0x00000000001ff813#64 ++ 0x1424709800270404#64: BitVec 256)
def a4 : W := (0x00000008f4e99068#64 ++ 0x2267810a219cf5e2#64 ++ 0x00000018c7e00668#64 ++ 0x22538942b398f1c2#64: BitVec 256)
def a5 : W := (0x00000003d90c0b0f#64 ++ 0xa49812f4de31635a#64 ++ 0x00000000f8000384#64 ++ 0x221a0265c6906312#64: BitVec 256)
def a6 : W := (0xfffffff47652e59d#64 ++ 0x59c26d215b5a39ad#64 ++ 0x0000001f00000408#64 ++ 0x48800402184818a8#64: BitVec 256)
def a7 : W := (a1 &&& a2)
def a8 : W := (a1 ||| a2)
def a9 : W := (a1 &&& a3)
def b0 : W := (a1 ||| a3)
def b1 : W := (a1 &&& a4)
def b2 : W := (a1 ||| a4)
def b3 : W := (a1 &&& a5)
def b4 : W := (a1 ||| a5)
def b5 : W := (a1 &&& a6)
def b6 : W := (a1 ||| a6)
def b7 : W := (a2 &&& a3)
def b8 : W := (a2 ||| a3)
def b9 : W := (a2 &&& a4)
def c0 : W := (a2 ||| a4)
def c1 : W := (a2 &&& a5)
def c2 : W := (a2 ||| a5)
def c3 : W := (a2 &&& a6)
def c4 : W := (a2 ||| a6)
def c5 : W := (a3 &&& a4)
def c6 : W := (a3 ||| a4)
def c7 : W := (a3 &&& a5)
def c8 : W := (a3 ||| a5)
def c9 : W := (a3 &&& a6)
def d0 : W := (a3 ||| a6)
def d1 : W := (a4 &&& a5)
def d2 : W := (a4 ||| a5)
def d3 : W := (a4 &&& a6)
def d4 : W := (a4 ||| a6)
def d5 : W := (a5 &&& a6)
def d6 : W := (a5 ||| a6)
def d7 : W := (a1 &&& b7)
def d8 : W := (a1 ||| b7)
def d9 : W := (a1 ||| b8)
def e0 : W := (a1 &&& b9)
def e1 : W := (a1 &&& c0)
def e2 : W := (a1 ||| c0)
def e3 : W := (a1 &&& c1)
def e4 : W := (a1 ||| c2)
def e5 : W := (a1 &&& c3)
def e6 : W := (a1 ||| c3)
def e7 : W := (a1 &&& c4)
def e8 : W := (a1 ||| c4)
def e9 : W := (a1 &&& c5)
def f0 : W := (a1 ||| c5)
def f1 : W := (a1 ||| c6)
def f2 : W := (a1 &&& c7)
def f3 : W := (a1 ||| c7)
def f4 : W := (a1 &&& c8)
def f5 : W := (a1 ||| c8)
def f6 : W := (a1 &&& c9)
def f7 : W := (a1 ||| c9)
def f8 : W := (a1 ||| d0)
def f9 : W := (a1 &&& d1)
def g0 : W := (a1 &&& d2)
def g1 : W := (a1 ||| d2)
def g2 : W := (a1 &&& d3)
def g3 : W := (a1 ||| d4)
def g4 : W := (a1 &&& d5)
def g5 : W := (a1 ||| d5)
def g6 : W := (a1 &&& d6)
def g7 : W := (a1 ||| d6)
def g8 : W := (a2 ||| a9)
def g9 : W := (a2 &&& b0)
def h0 : W := (a2 ||| b1)
def h1 : W := (a2 &&& b6)
def h2 : W := (a2 &&& c5)
def h3 : W := (a2 ||| c5)
def h4 : W := (a2 ||| c6)
def h5 : W := (a2 &&& c7)
def h6 : W := (a2 ||| c7)
def h7 : W := (a2 ||| c8)
def h8 : W := (a2 &&& c9)
def h9 : W := (a2 ||| c9)
def i0 : W := (a2 &&& d0)
def i1 : W := (a2 ||| d0)
def i2 : W := (a2 &&& d1)
def i3 : W := (a2 ||| d2)
def i4 : W := (a2 &&& d3)
def i5 : W := (a2 ||| d3)
def i6 : W := (a2 ||| d4)
def i7 : W := (a2 &&& d5)
def i8 : W := (a2 ||| d5)
def i9 : W := (a2 &&& d6)
def j0 : W := (a2 ||| d6)
def j1 : W := (a3 ||| a7)
def j2 : W := (a3 ||| b1)
def j3 : W := (a3 &&& b2)
def j4 : W := (a3 ||| b3)
def j5 : W := (a3 &&& b4)
def j6 : W := (a3 ||| b5)
def j7 : W := (a3 &&& b6)
def j8 : W := (a3 &&& c0)
def j9 : W := (a3 ||| c1)
def k0 : W := (a3 &&& c2)
def k1 : W := (a3 ||| c3)
def k2 : W := (a3 &&& c4)
def k3 : W := (a3 &&& d1)
def k4 : W := (a3 &&& d2)
def k5 : W := (a3 ||| d2)
def k6 : W := (a3 &&& d3)
def k7 : W := (a3 ||| d3)
def k8 : W := (a3 &&& d4)
def k9 : W := (a3 ||| d4)
def l0 : W := (a3 ||| d5)
def l1 : W := (a3 &&& d6)
def l2 : W := (a3 ||| d6)
def l3 : W := (a4 &&& b0)
def l4 : W := (a4 ||| b3)
def l5 : W := (a4 ||| c1)
def l6 : W := (a4 ||| c3)
def l7 : W := (a4 ||| c7)
def l8 : W := (a4 ||| c9)
def l9 : W := (a4 &&& d0)
def m0 : W := (a4 &&& d5)
def m1 : W := (a4 ||| d5)
def m2 : W := (a4 ||| d6)
def m3 : W := (a5 &&& a8)
def m4 : W := (a5 ||| a9)
def m5 : W := (a5 &&& b0)
def m6 : W := (a5 ||| b1)
def m7 : W := (a5 ||| b5)
def m8 : W := (a5 &&& b6)
def m9 : W := (a5 ||| b7)
def n0 : W := (a5 &&& b8)
def n1 : W := (a5 ||| c3)
def n2 : W := (a5 &&& c4)
def n3 : W := (a5 ||| c5)
def n4 : W := (a5 ||| c9)
def n5 : W := (a5 &&& d0)
def n6 : W := (a5 ||| d3)
def n7 : W := (a6 &&& a8)
def n8 : W := (a6 ||| b3)
def n9 : W := (a6 &&& b4)
def o0 : W := (a6 &&& b8)
def o1 : W := (a6 ||| c1)
def o2 : W := (a6 &&& c2)
def o3 : W := (a6 ||| c5)
def o4 : W := (a6 ||| c7)
def o5 : W := (a6 &&& c8)
def o6 : W := (a6 &&& d2)
def o7 : W := (a7 &&& c5)
def o8 : W := (a7 &&& c7)
def o9 : W := (a7 &&& c9)
def p0 : W := (a7 ||| d0)
def p1 : W := (a7 &&& d1)
def p2 : W := (a7 &&& d3)
def p3 : W := (a7 &&& d6)
def p4 : W := (a8 ||| c8)
def p5 : W := (a8 ||| d0)
def p6 : W := (a8 &&& d3)
def p7 : W := (b0 &&& c0)
def p8 : W := (b0 &&& c1)
def p9 : W := (b0 ||| c3)
def q0 : W := (b0 &&& c4)
def q1 : W := (b0 &&& d2)
def q2 : W := (b0 &&& d3)
def q3 : W := (b0 ||| d4)
def q4 : W := (b0 ||| d5)
def q5 : W := (b0 &&& d6)
def q6 : W := (b0 ||| d6)
def q7 : W := (b1 ||| b8)
def q8 : W := (b1 ||| c2)
def q9 : W := (b1 &&& d0)
def r0 : W := (b1 &&& d5)
def r1 : W := (b1 &&& d6)
def r2 : W := (b2 ||| d6)
def r3 : W := (b3 &&& b8)
def r4 : W := (b3 ||| c5)
def r5 : W := (b3 ||| c9)
def r6 : W := (b3 ||| d0)
def r7 : W := (b3 ||| d4)
def r8 : W := (b5 ||| b8)
def r9 : W := (b5 ||| c8)
def s0 : W := (b5 &&& d2)
def s1 : W := (b6 &&& b8)
def s2 : W := (b6 ||| c5)
def s3 : W := (b7 &&& d1)
def s4 : W := (b8 ||| d2)
def s5 : W := (b8 ||| d3)
def s6 : W := (b8 ||| d4)
def s7 : W := (b8 ||| d5)
def s8 : W := (b8 &&& d6)
def s9 : W := (b8 ||| d6)
def t0 : W := (b9 &&& d5)
def t1 : W := (c0 ||| d6)
def t2 : W := (c1 ||| d0)
def t3 : W := (c1 ||| d3)
def t4 : W := (c1 ||| d4)
def t5 : W := (c3 ||| c5)
def t6 : W := (c3 ||| d2)
def t7 : W := (c5 ||| d5)
def t8 : W := (c6 ||| d6)
def t9 : W := (c7 ||| d3)
def u0 : W := (c8 ||| d3)
def u1 : W := (c9 ||| d2)
def u2 : W := (d0 &&& d2)
def u3 : W := (a1 ||| h2)
def u4 : W := (a1 &&& h4)
def u5 : W := (a1 ||| h5)
def u6 : W := (a1 ||| h8)
def u7 : W := (a1 ||| i0)
def u8 : W := (a1 &&& i1)
def u9 : W := (a1 &&& i3)
def v0 : W := (a1 ||| i4)
def v1 : W := (a1 &&& i5)
def v2 : W := (a1 &&& i6)
def v3 : W := (a1 ||| i7)
def v4 : W := (a1 &&& j0)
def v5 : W := (a1 ||| j8)
def v6 : W := (a1 ||| k0)
def v7 : W := (a1 ||| k2)
def v8 : W := (a1 ||| k3)
def v9 : W := (a1 ||| k4)
def w0 : W := (a1 &&& k5)
def w1 : W := (a1 ||| k6)
def w2 : W := (a1 ||| l1)
def w3 : W := (a1 &&& l2)
def w4 : W := (a1 &&& l5)
def w5 : W := (a1 ||| m0)
def w6 : W := (a1 &&& m2)
def w7 : W := (a1 &&& n3)
def w8 : W := (a1 ||| n5)
def w9 : W := (a1 &&& n6)
def x0 : W := (a1 ||| o0)
def x1 : W := (a1 &&& o1)
def x2 : W := (a1 &&& s4)
def x3 : W := (a1 &&& t3)
def x4 : W := (a1 &&& u1)
def x5 : W := (a2 ||| e9)
def x6 : W := (a2 ||| f2)
def x7 : W := (a2 ||| f6)
def x8 : W := (a2 &&& f8)
def x9 : W := (a2 ||| g2)
def y0 : W := (a2 &&& g3)
def y1 : W := (a2 ||| g4)
def y2 : W := (a2 &&& g7)
def y3 : W := (a2 ||| j3)
def y4 : W := (a2 ||| j5)
def y5 : W := (a2 ||| j7)
def y6 : W := (a2 ||| k3)
def y7 : W := (a2 ||| k4)
def y8 : W := (a2 ||| k6)
def y9 : W := (a2 ||| l1)
def z0 : W := (a2 &&& l2)
def z1 : W := (a2 ||| m0)
def z2 : W := (a2 &&& m2)
def z3 : W := (a2 ||| n5)
def z4 : W := (a2 &&& n8)
def z5 : W := (a2 ||| q9)
def z6 : W := (a2 &&& s2)
def z7 : W := (a3 ||| e1)
def z8 : W := (a3 ||| e3)
def z9 : W := (a3 ||| e5)
def a10 : W := (a3 ||| e7)
def a11 : W := (a3 ||| g0)
def a12 : W := (a3 ||| g2)
def a13 : W := (a3 ||| g4)
def a14 : W := (a3 ||| g6)
def a15 : W := (a3 ||| h1)
def a16 : W := (a3 ||| i4)
def a17 : W := (a3 ||| i7)
def a18 : W := (a3 ||| i9)
def a19 : W := (a3 ||| m0)
def a20 : W := (a3 &&& m2)
def a21 : W := (a3 ||| m8)
def a22 : W := (a3 ||| n2)
def a23 : W := (a3 ||| o2)
def a24 : W := (a3 ||| p3)
def a25 : W := (a3 ||| s0)
def a26 : W := (a4 &&& d9)
def a27 : W := (a4 ||| e3)
def a28 : W := (a4 ||| e5)
def a29 : W := (a4 ||| f2)
def a30 : W := (a4 &&& f5)
def a31 : W := (a4 ||| f6)
def a32 : W := (a4 &&& f8)
def a33 : W := (a4 ||| g4)
def a34 : W := (a4 ||| h5)
def a35 : W := (a4 ||| h8)
def a36 : W := (a4 &&& i1)
def a37 : W := (a4 ||| i7)
def a38 : W := (a4 ||| i9)
def a39 : W := (a4 &&& j6)
def a40 : W := (a4 &&& l2)
def a41 : W := (a4 ||| m3)
def a42 : W := (a4 ||| m5)
def a43 : W := (a4 ||| m8)
def a44 : W := (a4 ||| n0)
def a45 : W := (a4 ||| n2)
def a46 : W := (a4 ||| o0)
def a47 : W := (a4 &&& p9)
def a48 : W := (a4 &&& q4)
def a49 : W := (a4 ||| s8)
def a50 : W := (a5 ||| e5)
def a51 : W := (a5 ||| e9)
def a52 : W := (a5 &&& f0)
def a53 : W := (a5 ||| f6)
def a54 : W := (a5 &&& f8)
def a55 : W := (a5 ||| g2)
def a56 : W := (a5 ||| h2)
def a57 : W := (a5 ||| h8)
def a58 : W := (a5 &&& i1)
def a59 : W := (a5 ||| i4)
def a60 : W := (a5 ||| k6)
def a61 : W := (a5 ||| k8)
def a62 : W := (a5 ||| l3)
def a63 : W := (a5 ||| l9)
def a64 : W := (a5 ||| o0)
def a65 : W := (a5 ||| q2)
def a66 : W := (a5 ||| q9)
def a67 : W := (a6 ||| e3)
def a68 : W := (a6 ||| e9)
def a69 : W := (a6 ||| f2)
def a70 : W := (a6 ||| h2)
def a71 : W := (a6 ||| h5)
def a72 : W := (a6 &&& i3)
def a73 : W := (a6 ||| k3)
def a74 : W := (a6 ||| k4)
def a75 : W := (a6 ||| m5)
def a76 : W := (a6 ||| n0)
def a77 : W := (a6 ||| p8)
def a78 : W := (a6 &&& q1)
def a79 : W := (a6 ||| q1)
def a80 : W := (a6 &&& s4)
def a81 : W := (a7 ||| l3)
def a82 : W := (a7 ||| n7)
def a83 : W := (a7 ||| q9)
def a84 : W := (b0 &&& l4)
def a85 : W := (b0 &&& l5)
def a86 : W := (b0 &&& s4)
def a87 : W := (b0 &&& s5)
def a88 : W := (b0 &&& t2)
def a89 : W := (b0 &&& t6)
def a90 : W := (b0 &&& u0)
def a91 : W := (b0 &&& u1)
def a92 : W := (b0 &&& u2)
def a93 : W := (b1 ||| r3)
def a94 : W := (b1 ||| r5)
def a95 : W := (b1 ||| t5)
def a96 : W := (b1 ||| t7)
def a97 : W := (b3 ||| n9)
def a98 : W := (b3 ||| q9)
def a99 : W := (b8 &&& m2)
def b10 : W := (b8 &&& r6)
def b11 : W := (b8 &&& t1)
def b12 : W := (c0 &&& r7)
def b13 : W := (c0 &&& r8)
def b14 : W := (c1 ||| o2)
def b15 : W := (c3 ||| p8)
def b16 : W := (c3 ||| q0)
def b17 : W := (c3 ||| q1)
def b18 : W := (c3 ||| u1)
def b19 : W := (c5 ||| r1)
def b20 : W := (c5 ||| t9)
def b21 : W := (c8 &&& p0)
def b22 : W := (c9 ||| u2)
def b23 : W := (d0 &&& q7)
def b24 : W := (d0 &&& r7)
def b25 : W := (d0 &&& t4)
def b26 : W := (d2 &&& p4)
def b27 : W := (d2 &&& p9)
def b28 : W := (d2 &&& q4)
def b29 : W := (d2 &&& r9)
def b30 : W := (d4 &&& s4)
def b31 : W := (d5 ||| q5)
def b32 : W := (d5 ||| s8)
def b33 : W := (d6 &&& p0)
def b34 : W := (d6 &&& q8)
def b35 : W := (d9 &&& p0)
def b36 : W := (e2 &&& q1)
def b37 : W := (e3 ||| l3)
def b38 : W := (e6 &&& i5)
def b39 : W := (g0 ||| k8)
def b40 : W := (g0 ||| t7)
def b41 : W := (g2 ||| r4)
def b42 : W := (h4 &&& o3)
def b43 : W := (h4 &&& q1)
def b44 : W := (h4 &&& u2)
def b45 : W := (i1 &&& n1)
def b46 : W := (i1 &&& q1)
def b47 : W := (i6 &&& q1)
def b48 : W := (l2 &&& q1)
def b49 : W := (m2 &&& p7)
def b50 : W := (n3 ||| p6)
def b51 : W := (a2 ||| a78)
def b52 : W := (a2 &&& a79)
def b53 : W := (a3 ||| x3)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer4 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [[a5,a4,a14,a6,b8],[a5,a20,u9,a6,a2]] else [[a5,a3,u9,a2,o3],[a42,c8,b0,a6,b8]]) else (if b < 3 then [] else [[a5,a11,a2,a74]])) else (if b < 6 then (if b < 5 then [[a5,q1,l0,a6,a2],[q1,c8,a1,a6,b8]] else [[a54,q1,a3,a6,a2],[a5,a4,a14,a6,y9],[a5,c6,a1,a74,b8],[q1,c8,a6,a2,b8]]) else (if b < 7 then [[w0,a5,k4,a6,b8],[m6,a4,z8,a6,a2],[a4,l0,b31,a6,a2]] else [[m5,l3,l0,a6,a2],[a5,d2,a1,d0,a99],[m6,a4,j4,a6,b8]]))) else (if b < 12 then (if b < 10 then (if b < 9 then [[g0,a5,u2,a6,b8],[m5,a96,a3,a6,a2],[a5,a4,a3,b38,a6]] else [[d2,c8,a1,a2,a74],[d2,c8,b0,a6,b8]]) else (if b < 11 then [[b1,a5,a4,a6,b10],[a5,c6,b0,a2,a74],[m6,a4,a3,a67,a2],[n3,k7,a1,a6,b8]] else [[c1,q1,a3,a6,c2],[m5,a62,a3,a6,a2],[a5,k4,a11,a6,a2],[a5,q1,a3,a6,a2],[a4,x0,a64,d0,b8]])) else (if b < 14 then (if b < 13 then [[a5,a4,b0,a74,b8],[a5,a85,a3,a6,a2],[a4,a1,a64,d0,b8]] else [[a5,c5,q1,a6,b8],[a5,l9,w8,a6,b8],[a5,j2,a1,a2,a74]]) else (if b < 15 then [[g0,k4,c8,a6,y7],[g0,n3,a3,a6,y7],[a5,a4,a7,a6,b23],[a5,a4,v1,a6,k1]] else [[a5,a3,v1,a2,o3],[n3,k7,b0,a6,a2]])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [[a5,a4,q5,a6,a18],[a5,a4,a14,a6,s8],[a5,a1,a74,b8,s4]] else [[g0,k4,c8,a2,a74],[g0,n3,a3,a2,a74],[a4,b0,a64,a2,d0]]) else (if b < 19 then [[x4,a5,a20,a6,a2],[a5,a20,a91,a6,a2],[a5,a3,u4,a2,o3],[a5,a1,d0,b8,a49],[a62,j9,b0,a6,a2]] else [[a5,e1,z7,a2,o3]])) else (if b < 22 then (if b < 21 then [[a5,a26,a3,a6,x8],[a5,a84,a3,a2,o3]] else [[n3,a3,a7,a6,h0],[n3,a3,e1,a6,a2]]) else (if b < 23 then [[g0,a5,a11,a2,a74],[a5,q1,a3,i9,a6],[a5,a3,e1,o3,b8],[n4,u2,a1,a6,a2],[g0,a5,a74,b8]] else [[a5,l3,b0,a6,a18],[n3,a3,p7,a6,a2],[n3,a12,a1,a6,a2]]))) else (if b < 28 then (if b < 26 then (if b < 25 then [[a5,k4,a1,a80,b8],[b29,a3,a1,a6,a2]] else []) else (if b < 27 then [] else [[d2,z8,b4,a6,a2]])) else (if b < 30 then (if b < 29 then [[a5,d2,e7,a6,k1],[d2,j4,b4,a6,b8]] else [[a5,l9,a1,a6,a15],[a5,q1,c8,a6,b8]]) else (if b < 31 then [[g0,a5,k4,a6,b8],[a5,b36,a3,a6,a2]] else [[a5,l3,z8,a6,a2],[a5,a30,a3,h1,a6],[d2,a3,b4,a67,a2]]))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [[m5,l3,c8,a6,b8],[a5,l3,j4,a6,b8]] else [[a5,c5,j1,a6,h0],[a5,a4,b0,o3,b8],[a5,k4,x2,a6,b8],[a5,a3,a1,z5,o3]]) else (if b < 35 then [[a5,u2,a1,a6,h9]] else [[a5,l3,a3,a67,a2],[a5,b40,a3,a6,a2],[a5,q1,a3,a6,b51],[a4,a3,v1,n1,a6],[q1,m9,a3,a6,a2]])) else (if b < 38 then (if b < 37 then [[a5,x0,a46,d0,b8],[a4,a3,a7,b34,a6]] else [[g0,a5,a3,a2,b24],[a5,l9,a1,o4,b8],[a5,a4,b5,a6,b10],[a5,q1,a3,a6,i8],[a5,a1,a46,d0,b8]]) else (if b < 39 then [[g0,n3,a3,a2,o3],[a54,a48,l0,a6,a2],[a5,k4,a86,a6,a2]] else [[a5,a1,c0,a74,b8],[m6,a4,a3,z4,a6],[n3,a3,u9,a6,a2]]))) else (if b < 44 then (if b < 42 then (if b < 41 then [[m5,l3,a3,a6,i8]] else [[a5,a47,a3,h1,a6],[a5,a4,x1,a6,k1],[a5,a4,w2,a6,a18],[d2,a3,n9,n8,a2],[d2,a3,a97,a6,a2]]) else (if b < 43 then [[a5,a40,b0,a6,b8],[a5,b0,a2,a46,d0]] else [[a5,q1,a3,h1,a6],[q1,d2,c8,a6,b8]])) else (if b < 46 then (if b < 45 then [[a5,a4,a1,o1,a23]] else [[a54,a48,a3,a6,a2]]) else (if b < 47 then [[a5,z7,a2,c0,o3]] else [[a5,a47,a7,a6,k1],[a5,a4,a14,a6,a18]])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [[q1,c8,b0,a6,b8],[d2,c8,a1,a74,b8]] else [[d2,a3,e7,n1,a6],[a3,e7,n1,a6,t6]]) else (if b < 51 then [[m5,a62,a3,a6,b8],[a5,k4,a11,a6,b8],[a5,q1,a3,a6,b8],[d2,c8,b0,a6,y7]] else [[a5,a85,a3,a6,b8]])) else (if b < 54 then (if b < 53 then [[a5,a4,f3,o3,b8],[a5,a11,a6,a2,a74]] else [[a98,b29,a3,a6,a2],[n3,a3,v1,a6,a2],[a63,l0,a1,a6,a2],[d2,c8,b0,a2,a74]]) else (if b < 55 then [] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [[a5,a4,a6,k1,b16],[a4,b0,a64,d0,b8],[n3,a3,u4,a6,a2]] else [[a5,a3,u4,o3,b8],[a5,a1,i3,a74,b8]]) else (if b < 59 then [[n2,q1,a3,a6,a2],[a84,n3,a3,a6,a2]] else [[a5,q1,a3,a6,z2]])) else (if b < 62 then (if b < 61 then [[n3,a3,e1,a6,b8],[d2,a3,b4,z4,a6]] else [[a5,a26,a3,a6,s1],[b29,a3,a6,b6,a2]]) else (if b < 63 then [[a5,d2,a1,a74,b11],[a5,a3,z7,a2,o3],[a4,a3,x1,n1,a6]] else [[b29,a3,a1,a6,b8]])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [[a5,l3,a3,z4,a6]] else [[a5,c5,a87,a6,a2],[a5,a4,a11,a2,a74],[a5,d2,a1,a6,b10],[a1,a64,d0,b8,b18]]) else (if b < 67 then [[a98,a5,a3,a2,o3],[a5,b44,a1,a6,b8]] else [[d3,a5,a1,a74,b8],[m8,a62,a3,a6,a2],[a5,b20,a1,a6,b8],[a5,d2,v9,a74,b8],[c8,u1,a1,a2,d0]])) else (if b < 70 then (if b < 69 then [[b29,a3,b0,a6,a2]] else []) else (if b < 71 then [[a5,c6,b0,o3,b8]] else [[g0,a5,a6,a74,b8],[a5,c5,a11,a6,b8],[a4,n3,b0,a6,b8]]))) else (if b < 76 then (if b < 74 then (if b < 73 then [[a5,l3,g9,a6,k1],[a5,a4,a12,h1,a6]] else [[a54,a26,a3,a6,a2],[a5,j2,a1,o3,b8],[a55,a4,a3,h1,a6]]) else (if b < 75 then [[a54,l3,a3,a6,x8]] else [[g0,a3,c8,a2,a74],[d2,z8,a1,a6,c2]])) else (if b < 78 then (if b < 77 then [] else [[a5,a62,a3,a6,x8],[a5,a3,b39,a6,a2],[d2,a3,g5,i9,a6]]) else (if b < 79 then [] else [[d2,a3,a1,a67,c2]])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [[w9,a5,a3,a2,o3],[a5,l3,a3,a6,x8],[a5,l3,b0,o3,b8]] else [[a5,a4,a1,a67,b10],[a5,b0,a46,d0,b8]]) else (if b < 83 then [[a54,l9,a1,a6,b8],[a5,b27,a6,a2,k1]] else [])) else (if b < 86 then (if b < 85 then [[g0,a5,a4,a74,b8],[a5,u2,a1,d6,b8],[n4,a3,a91,a6,a2]] else [[g0,c8,a2,d0,m2],[a5,l9,a6,b8,p9]]) else (if b < 87 then [[g0,c8,a1,a2,a74],[a5,b41,a3,a6,a2],[a62,a3,g6,a6,a2],[a63,a3,a1,a6,i8]] else [[a5,a4,a82,a6,k1]]))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else [[d2,b21,a1,a6,a2],[d2,c8,a1,y7,a74]]) else (if b < 91 then [[d2,j9,b0,a6,c2]] else [[a5,k4,a11,a6,y7],[a5,q1,a3,a6,y7],[a5,q1,a25,a6,a2],[q1,c8,a6,a2,d0]])) else (if b < 94 then (if b < 93 then [[a5,a4,a6,a8,b10]] else [[g0,a5,a3,a6,a99],[a5,a4,z8,a6,h0],[l3,a3,g9,n1,a6],[a4,a3,e7,a6,a64]]) else (if b < 95 then [[a5,k4,a11,a2,a74],[a5,q1,a3,a2,a74]] else [[g0,a20,c8,a6,a2],[g0,a3,a61,a6,a2],[a5,b0,a6,a38,a18],[n3,a3,u4,a6,b8]]))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else [[a5,a4,a3,a67,h0]]) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [[n3,a3,z7,a6,a2]] else [[a5,a3,a7,a6,a95],[d2,a11,c8,a6,b8],[q1,c8,a6,b8]]) else (if b < 103 then [] else [[a5,a4,q0,a6,k1]]))) else (if b < 108 then (if b < 106 then (if b < 105 then [[e3,a62,a3,a6,a2],[a98,n3,a3,a6,a2],[a5,b0,c0,o3,b8]] else [[a5,d2,a1,a74,b8]]) else (if b < 107 then [] else [[a5,a3,a81,a2,o3],[a5,a11,a2,d4,d0]])) else (if b < 110 then (if b < 109 then [[w0,a5,a3,a2,a74],[a4,a3,a82,n1,a6],[n3,c6,b0,a6,b8],[d2,c8,a10,a6,a2]] else [[a44,c8,b0,a6,b8]]) else (if b < 111 then [[a4,n3,a1,a74,b8]] else [[g0,a5,c8,a2,a74],[a5,a26,a3,h1,a6],[n3,j2,a1,a6,b8]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [[d2,a61,a1,a2,a74]] else [[g0,a5,k4,a74,b8],[a5,d2,b0,a6,a18]]) else (if b < 115 then [[a5,q1,a20,a6,a2],[a4,e7,n1,a6,k1]] else [[g0,a5,a3,h3,o3],[a5,q1,a3,a2,o3],[a4,l0,a1,a6,s8]])) else (if b < 118 then (if b < 117 then [[a5,a4,b4,a6,b10],[a5,a1,a74,b8,h4]] else [[a5,l3,a3,a77,a2],[a5,k4,e1,a6,b8]]) else (if b < 119 then [[b3,b29,a3,a6,a2],[w9,n3,a3,a6,a2],[l3,n3,b0,a6,b8],[b29,a3,a7,a6,a2]] else [[a5,l3,a3,a6,a15],[a4,a3,u8,a6,a64]]))) else (if b < 124 then (if b < 122 then (if b < 121 then [[a5,a1,b30,d0,b8]] else [[a5,l3,a3,a6,s1]]) else (if b < 123 then [[a5,a39,a3,h1,a6],[a62,a3,a1,i9,a6]] else [[a5,b28,l0,a6,a2],[a62,a3,a6,n8,a2]])) else (if b < 126 then (if b < 125 then [[a54,b28,a3,a6,a2],[a5,a4,e6,a6,b10],[a4,a3,q0,n1,a6]] else [[g0,d2,c8,a2,a74],[n3,a3,e1,a2,o3]]) else (if b < 127 then [[g0,a5,d4,d0,b8],[n3,d2,v9,a6,b8]] else [[a5,a4,a1,d0,a99],[a5,a3,a83,a2,o3],[b29,a3,a1,a6,b13]]))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [[w0,a5,a20,a6,a2],[b29,a3,a1,a2,o3]] else [[w0,a5,a3,a2,o3],[a5,a39,j1,a6,a2]]) else (if b < 131 then [[a54,a62,a3,a6,a2],[a5,b43,a3,a6,a2],[a5,b28,a3,a6,a2]] else [[a5,q1,a3,a6,h6],[a5,q1,j9,a6,a2]])) else (if b < 134 then (if b < 133 then [[d3,a5,b0,o3,b8],[g0,a5,a3,a2,a74],[a5,l9,b0,a6,b8],[a5,a85,j9,a6,a2],[k7,a61,a1,a6,a2]] else [[a54,l3,a3,a6,a2]]) else (if b < 135 then [] else [[w4,a5,a3,a2,o3],[a5,k4,u9,a6,b8],[a5,a84,a3,a6,h3]]))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else [[a5,b27,a3,a6,a2],[a5,d2,a14,a6,b8],[a5,a3,a6,a2,b17],[d2,a22,b0,a6,a2]]) else (if b < 139 then [[a5,a4,a1,o4,a18]] else [[b29,a3,a14,a6,a2]])) else (if b < 142 then (if b < 141 then [[a5,a3,a1,b13,o3]] else [[a5,a3,a82,a6,l6],[a4,l0,a1,a6,b32]]) else (if b < 143 then [[n3,b0,a6,c0,b8],[d2,a3,m7,h1,a6]] else [])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[a5,b47,a3,a6,a2],[a4,a3,a1,b33,c2],[a4,l0,q5,a6,a2]] else [[n3,a3,a81,a6,a2]]) else (if b < 147 then [[a5,l3,a3,b15,a6]] else [[a5,e7,a6,l6,k1]])) else (if b < 150 then (if b < 149 then [[b1,a5,a1,a74,b8],[g0,a5,a20,a6,b11],[a5,a4,e7,a6,k1],[a4,a3,a1,a6,b32],[b29,a3,f0,a6,a2]] else [[o6,a5,a1,a74,b8],[a93,a5,k4,a6,b8],[a5,u2,a1,a6,b8],[a5,b46,a3,a6,a2],[a5,d2,b0,a74,b8],[d2,a1,a64,d0,b8]]) else (if b < 151 then [[a3,a89,n1,a6,a2]] else [[b1,a5,a3,h1,o3],[a5,l9,f3,a6,b8],[a4,a1,n1,a6,b10]]))) else (if b < 156 then (if b < 154 then (if b < 153 then [[g0,a5,a20,a6,a2],[a5,a47,a6,x8,k1],[a5,k4,u4,a6,b8],[a5,a3,a11,a2,a74]] else [[b3,m6,a3,a2,o3],[g0,a5,a3,a2,o3],[g0,n3,a3,a6,h3],[k4,q1,c8,a6,a2],[k4,n3,a11,a6,a2],[q1,n3,a3,a6,a2]]) else (if b < 155 then [] else [[a5,b37,a3,a6,a2]])) else (if b < 158 then (if b < 157 then [] else [[a5,k4,z7,a6,a2]]) else (if b < 159 then [[b1,a5,j1,a2,o3],[a5,q1,a3,a6,g8]] else [[m6,r4,a3,a6,a2]]))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [[g0,n4,k4,a6,a2],[a5,a94,k4,a6,a2],[a5,a4,g6,a6,b10]] else []) else (if b < 163 then [[a5,a11,a2,d0,m2]] else [[b3,b26,a3,a6,a2],[a5,a11,a1,a2,a74],[a5,k5,a1,a74,b8],[a4,q1,c8,a6,b8],[d2,c8,a1,a6,a15]])) else (if b < 166 then (if b < 165 then [] else []) else (if b < 167 then [[a62,a3,b0,i9,a6]] else [[f4,a62,a3,a6,a2],[w0,n3,a3,a6,a2]]))) else (if b < 172 then (if b < 170 then (if b < 169 then [[b1,a5,a3,z6,o3],[a5,a62,a3,h1,a6],[a5,k5,b0,a2,a74],[a3,e7,n1,a6,l6]] else [[g0,u2,c8,a6,a2],[a5,a4,a88,a6,b8],[a5,b43,a3,a6,b8],[a4,a3,e7,n1,a6]]) else (if b < 171 then [[d3,n3,b0,a6,b8],[a5,d2,b0,o3,b8]] else [[g0,a5,a3,a74,b8],[a5,l9,a1,a74,b8],[a5,l3,a3,h1,a6],[a5,a4,a6,k1,b35]])) else (if b < 174 then (if b < 173 then [[g0,a5,k4,a6,h9],[g0,k4,n3,a6,b8],[a54,l3,a3,a6,b8],[a5,a20,a11,a6,a2],[a5,a3,a91,a6,a2],[d2,l0,g6,a6,a2]] else [[w4,n3,a3,a6,a2],[a52,a62,a3,a6,a2],[a5,a84,a3,a6,a2],[a5,a3,a11,a2,o3],[a62,c8,b0,a6,b8]]) else (if b < 175 then [[a5,a4,e7,a6,a23],[a5,a4,u8,a6,k1]] else [[a5,a1,d0,b8,b18],[a4,n3,b0,o3,b8]])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [] else [[a5,l3,a7,a6,k1],[a4,a3,q5,a6,i8]]) else (if b < 179 then [[a5,a3,a1,x9,o3]] else [[a5,a63,b0,a6,b8],[a63,a3,g5,a6,a2]])) else (if b < 182 then (if b < 181 then [[n4,q1,a3,a6,a2]] else [[g0,a5,d0,b8,m2],[a5,b48,a3,a6,a2],[a5,b0,o3,b8,h4]]) else (if b < 183 then [[g0,a5,a1,a74,b8],[a5,a4,a1,a74,b11],[a5,a4,b0,s8,d0],[a5,a4,a6,b10,p9],[a3,a61,e1,a6,a2]] else [[g0,a5,a2,a74,b8],[n4,b22,a1,a6,a2],[b50,a3,a1,a6,a2],[g0,c8,a2,a74]]))) else (if b < 188 then (if b < 186 then (if b < 185 then [[a5,a39,b0,a6,b8],[a5,a3,a89,a6,a2],[d2,c8,v9,a6,b8],[a1,a64,a46,d0,b8]] else [[a5,a4,a1,a6,b10],[a5,a3,b49,a6,a2]]) else (if b < 187 then [[p8,a62,a3,a6,a2],[a5,a4,a6,a18,p9],[a62,a3,a6,a75,a2]] else [[x4,n4,a20,a6,a2],[a5,a4,a1,o3,a15],[a5,a4,v9,a74,b8],[a5,q1,a6,d0,b8]])) else (if b < 190 then (if b < 189 then [[a5,l3,a3,a6,z6],[d2,a3,x1,a6,c2]] else [[b1,n3,a3,h1,a6],[a5,a4,b53,a6,a2],[a5,a4,a1,a67,k1]]) else (if b < 191 then [] else [[w7,a62,a3,a6,a2],[g0,a5,a20,a6,b8],[g0,k4,c8,a6,a2],[g0,n3,a3,a6,a2],[a5,a4,a90,a6,b8]])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [[g0,a5,a3,o3,b8],[a5,q1,a3,a6,h9]] else [[a5,u2,b0,a6,b8]]) else (if b < 195 then [] else [[a4,a3,u8,n1,a6],[a62,a3,q5,a6,a2]])) else (if b < 198 then (if b < 197 then [[b1,n3,j1,a6,a2],[a5,a3,b49,i9,a6]] else [[a5,a30,a3,a6,x8]]) else (if b < 199 then [[g0,a20,a61,a6,a2],[l3,a3,a7,n1,a6],[a4,a1,a24,n1,a6]] else [[m8,q1,a3,a6,a2],[a4,b0,n1,a6,a18]]))) else (if b < 204 then (if b < 202 then (if b < 201 then [[g0,a5,a20,a6,z2],[a5,a1,a6,b12,b10]] else []) else (if b < 203 then [[b3,b26,a3,a6,b8],[a5,d2,a11,a2,a74],[a5,a3,e1,h3,o3]] else [[n0,a4,a1,a6,a23],[a58,a4,a1,a6,k1]])) else (if b < 206 then (if b < 205 then [[a5,l7,a1,a74,b8],[a4,a1,a76,d0,h7],[a4,a1,d6,d0,s7]] else [[b3,a62,a3,a6,a2],[a5,a44,a1,a74,b8],[d2,a3,g6,a6,i8]]) else (if b < 207 then [[a4,z8,a1,n1,a6],[a63,a3,a1,a6,z3]] else [[a5,a47,a3,a6,x8]])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [[n3,d2,b0,a6,b8],[d2,l0,a1,i9,a6]] else [[a5,q1,a3,a6,x8],[b29,a1,j6,a6,b8]]) else (if b < 211 then [[a4,a3,a1,n1,a67]] else [[q1,a3,c8,a6,a2],[n3,a3,a11,a6,a2],[a62,a3,j4,a6,a2]])) else (if b < 214 then (if b < 213 then [[g0,a5,a3,y7,a74],[a5,a84,a3,a6,b8]] else [[b1,a5,b0,o3,b8],[a5,q1,a6,a2,k1],[a5,e1,d4,d0,b8]]) else (if b < 215 then [[a5,u2,a1,o0,b8]] else [[b1,a5,c5,a6,a15],[l9,a1,a64,d0,b8]]))) else (if b < 220 then (if b < 218 then (if b < 217 then [[n3,a3,a1,a6,x9],[d2,a21,a1,a6,b8]] else [[a5,c5,z7,a6,b8],[a5,b19,a14,a6,b8],[a5,q1,a3,o4,a2]]) else (if b < 219 then [[x4,a3,a61,a6,a2],[a5,l9,a87,a6,a2],[a5,a4,j6,a6,a15],[a5,a4,a10,a6,k1]] else [[a5,l4,a1,a6,b10],[a5,a3,e1,a2,a74],[n3,b0,a6,b8,h4]])) else (if b < 222 then (if b < 221 then [[c1,d2,a1,a6,a23],[n2,d2,a1,a6,k1],[a5,a4,j6,a6,s1]] else [[g0,a5,d2,a74,b8],[a4,j9,b0,n1,a6]]) else (if b < 223 then [] else []))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [[a4,a3,a1,b45,a6]] else [[a5,a4,a1,a74,b8],[a65,q1,a3,a6,a2],[a4,n3,a1,a6,a15],[d2,c8,v9,a6,y7]]) else (if b < 227 then [[m5,b26,a3,a6,a2],[a5,l5,a1,b25,b8]] else [])) else (if b < 230 then (if b < 229 then [[d2,c8,v9,a2,a74]] else [[a58,a4,a1,a6,a23],[a5,a26,j4,a6,b8],[a5,a4,b0,a6,b10],[a5,k7,a1,o3,b8],[a66,a3,a1,a2,o3],[b29,a12,a1,a6,a2]]) else (if b < 231 then [[g0,k4,c8,a6,b8],[g0,n3,a3,a6,b8],[a5,q1,a3,a6,h3],[a5,a20,a1,a72,a2],[m4,q1,a3,a6,a2]] else []))) else (if b < 236 then (if b < 234 then (if b < 233 then [[g0,c8,a6,a2,a74],[a5,a4,z7,a2,o3],[a5,u2,a1,a74,b8],[a4,a61,a1,a2,a74],[a4,a61,b0,a6,b8]] else [[a5,a4,b0,a6,a18]]) else (if b < 235 then [[a5,k7,b0,a2,o3],[q1,a3,n1,a6,a2]] else [[g0,a5,a20,a2,a74]])) else (if b < 238 then (if b < 237 then [[a5,l9,b0,o3,b8]] else [[a5,a3,u9,a2,a74]]) else (if b < 239 then [] else [[a5,a20,e1,a6,a2],[a4,a3,a10,n1,a6]])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [[a5,a3,a7,h0,o3],[a5,a3,e1,a2,o3],[a5,a1,b42,d0,b8],[n3,a3,e1,a6,h3]] else [[d2,a3,a1,o2,o1],[d2,a3,a1,b14,a6],[a3,a1,b14,a6,t6]]) else (if b < 243 then [[a5,a3,p7,a2,o3],[a5,a12,a1,a2,o3],[a63,a3,w8,a6,a2]] else [[a55,a3,a1,a2,o3]])) else (if b < 246 then (if b < 245 then [[b3,a62,a3,a6,b8]] else [[g0,a4,c8,a2,a74]]) else (if b < 247 then [[a5,a47,a3,a6,a15],[a5,u2,a11,a6,a2],[a4,n3,v9,a6,b8]] else [[n3,d2,a1,a74,b8]]))) else (if b < 252 then (if b < 250 then (if b < 249 then [[a5,u4,d4,d0,b8]] else [[a5,k4,q1,a6,b8]]) else (if b < 251 then [[a54,a30,a3,a6,a2],[q1,a3,c8,a6,b8]] else [[b1,n3,b0,a6,b8],[a5,a92,a1,a6,b8]])) else (if b < 254 then (if b < 253 then [[a5,a4,f3,a6,a18]] else [[w4,a5,a3,a2,b25],[a5,a3,g9,a6,a95],[a5,z7,a2,d4,d0]]) else (if b < 255 then [] else (if b < 256 then [] else [[a5,q1,a3,a6,b52],[b29,a3,g6,a6,a2]])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer5 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [[a5,a4,a3,x1,a6,a2],[a4,a3,a1,n1,a6,b8]] else [[a5,a4,a3,b0,a6,h3]]) else (if b < 3 then [[a5,u2,a3,a1,a6,a2]] else [[a5,a4,a3,a1,a6,y8],[a5,a4,a3,w1,a6,a2],[a60,a4,a3,a1,a6,a2]])) else (if b < 6 then (if b < 5 then [] else [[a4,a3,b0,n1,a6,a2]]) else (if b < 7 then [[c1,a4,a3,a1,n1,a6],[a5,a4,a3,a1,i9,a6]] else []))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else [[a5,a4,a3,g6,a6,b8]]) else (if b < 11 then [[a4,c8,a1,d6,a2,d0]] else [[a5,a27,a3,a1,a6,a2]])) else (if b < 14 then (if b < 13 then [[a5,a4,a3,u3,a6,a2]] else [[a5,l7,a3,a1,a6,b8],[d2,a3,a1,m7,a6,a2]]) else (if b < 15 then [] else [])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [] else [[k4,d2,c8,a1,a6,a2],[n3,d2,a3,a1,a6,a2]]) else (if b < 19 then [[a5,l7,a3,b0,a6,a2]] else [])) else (if b < 22 then (if b < 21 then [] else [[a5,a4,a3,a1,a6,i8]]) else (if b < 23 then [[a5,d2,a3,a1,a6,g8]] else []))) else (if b < 28 then (if b < 26 then (if b < 25 then [] else []) else (if b < 27 then [] else [[a5,a4,a3,a1,h1,a6],[a5,a4,l0,a1,a6,b8],[a5,d2,a3,d8,a6,a2]])) else (if b < 30 then (if b < 29 then [] else [[a5,l4,a3,a1,a6,a2]]) else (if b < 31 then [[g0,a5,d2,a3,a6,b8]] else []))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [] else [[a5,a4,a7,a1,a6,k1],[a5,a3,a1,a6,l6,b8]]) else (if b < 35 then [[n0,a4,a3,a1,a6,h7],[a5,a4,a3,a1,a6,b8]] else [])) else (if b < 38 then (if b < 37 then [[a5,a3,u1,a1,a6,a2]] else []) else (if b < 39 then [[w9,a5,a4,a3,a6,a2],[a5,a3,b0,a6,l6,a2]] else [[a5,a4,a3,b0,a6,a2]]))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else [[a5,c5,a4,b0,a6,b8],[a5,a4,a3,f7,a6,a2]]) else (if b < 43 then [[a5,l3,a3,a1,a6,a2],[a5,a4,a3,a1,a6,z0]] else [[a5,a4,a3,w6,a6,a2],[a5,a4,a3,a1,a6,z2]])) else (if b < 46 then (if b < 45 then [[n4,a4,a1,a6,a2,d0],[n4,d2,a3,a1,a6,a2],[a4,l0,a1,a6,d6,a2]] else [[a5,l9,a3,a1,a2,o3]]) else (if b < 47 then [] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else []) else (if b < 51 then [[a5,a4,a3,b0,i9,a6]] else [[a5,d2,a1,a6,d0,b8]])) else (if b < 54 then (if b < 53 then [] else []) else (if b < 55 then [[g0,a5,a3,a6,a2,m2],[a4,a3,a7,a1,n1,a6]] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [[a5,a4,a1,a6,k1,c4],[a5,a4,a1,a6,d0,h9],[a5,d2,a3,a1,a6,h9]] else [[a5,a4,c8,b0,a6,b8]]) else (if b < 59 then [[a5,a4,a3,f3,a6,a2]] else [])) else (if b < 62 then (if b < 61 then [[b1,n3,a3,a1,a6,a2],[a5,a4,a3,a1,a6,s7]] else []) else (if b < 63 then [] else [[m8,d2,a3,a1,a6,a2]])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else [[a5,a4,a3,b0,a6,i8]]) else (if b < 67 then [[a5,a4,a3,w3,a6,a2]] else [])) else (if b < 70 then (if b < 69 then [[a5,l4,a3,a1,a6,b8]] else []) else (if b < 71 then [] else [[a5,a4,a3,b0,h1,a6],[a5,d2,a3,e6,a6,a2]]))) else (if b < 76 then (if b < 74 then (if b < 73 then [[a5,a4,a1,d4,d0,b8]] else [[a5,l4,a3,b0,a6,a2]]) else (if b < 75 then [] else [[a5,a4,a3,v2,a6,a2],[n3,a3,k5,a1,a6,a2],[d2,a3,c8,a1,a6,a2]])) else (if b < 78 then (if b < 77 then [] else [[a5,l3,a3,a6,a2,f8],[a5,a4,a3,v4,a6,a2],[a5,a4,a3,u5,a6,a2],[a5,m1,a3,a1,a6,a2],[a5,d2,a1,a6,a2,k1],[a4,a3,a1,n1,a6,c4],[a4,a3,a1,a6,d6,i8]]) else (if b < 79 then [[a5,a4,a3,b0,a6,b8],[a5,d2,a3,e1,a6,a2]] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [[a5,a4,a3,f7,a6,b8]] else [[a5,l3,a3,a1,a6,b8],[a5,a4,a3,a1,a71,a2],[a5,d2,a3,a1,o4,a2]]) else (if b < 83 then [] else [])) else (if b < 86 then (if b < 85 then [] else []) else (if b < 87 then [[a5,l3,a3,b0,a6,a2],[a5,a4,a3,e7,a6,c2],[a5,a3,e1,a6,a2,d4]] else [[w0,a5,a4,a3,a6,a2]]))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else []) else (if b < 91 then [] else [])) else (if b < 94 then (if b < 93 then [] else [[w4,a5,a4,a3,a6,a2]]) else (if b < 95 then [[a5,d2,a3,a1,a6,h3],[m4,d2,a3,a1,a6,a2]] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else [[a5,a4,a3,f3,a6,b8]]) else (if b < 99 then [[a5,a4,a20,a1,a6,a2],[d2,a3,a1,n1,a6,a2]] else [[a5,a4,a3,a1,a2,o3]])) else (if b < 102 then (if b < 101 then [[a5,a4,a3,a6,a2,u7]] else []) else (if b < 103 then [] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else []) else (if b < 107 then [[a5,a4,a1,d6,d0,b8]] else [[a5,a4,a3,e7,a6,a2],[a5,a4,a3,a1,a6,x5],[a5,d2,a3,g6,a6,a2]])) else (if b < 110 then (if b < 109 then [[a5,a40,a3,a1,a6,a2]] else [[b1,a5,a4,a3,h1,a6]]) else (if b < 111 then [[a5,a4,a3,a14,a6,a2]] else [[b3,m6,a4,a3,a6,a2],[g0,a5,a4,a3,a6,a2]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else [[a5,a4,a3,a1,y2,a6],[a5,a34,a3,a1,a6,a2],[a5,k4,d2,a1,a6,b8]]) else (if b < 115 then [[a5,a4,a3,a1,a6,y0],[a5,a4,a3,g5,a6,a2],[a5,l5,a3,a1,a6,a2],[a5,a3,a1,a6,a2,a38],[d2,a3,c8,a1,a6,b8]] else [[n0,a4,a3,a1,a6,c2],[a5,a4,a3,a1,a6,h6]])) else (if b < 118 then (if b < 117 then [[a5,a4,a3,a1,a6,x7],[a5,m1,a3,a1,a6,b8]] else [[a5,l9,a1,a6,d0,b8]]) else (if b < 119 then [[a5,a31,a3,a1,a6,a2],[a53,a4,a3,a1,a6,a2]] else [[a5,a4,a3,f0,a6,a2],[d2,a3,c8,b0,a6,a2]]))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else [[a5,m1,a3,b0,a6,a2]]) else (if b < 123 then [[a5,a4,a3,v0,a6,a2]] else [[a5,a4,a3,a1,a6,y4]])) else (if b < 126 then (if b < 125 then [[a5,a42,a3,a1,a6,a2]] else [[a5,l3,a3,b0,a6,b8],[a5,d2,l0,a1,a6,a2]]) else (if b < 127 then [[a5,a4,a3,a1,a6,y1],[a5,a4,a13,a1,a6,a2]] else [[a5,a33,a3,a1,a6,a2]]))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [[a5,a4,a3,v6,a6,a2]] else []) else (if b < 131 then [] else [[a5,a4,a3,a11,a6,a2]])) else (if b < 134 then (if b < 133 then [[c1,d2,a3,a1,a6,c2],[b3,d2,a3,b4,a6,a2],[a5,a41,a3,a1,a6,a2],[a5,d2,a3,a1,a6,a2],[a5,a3,a1,a6,a2,t6]] else [[a5,a4,a3,u8,a6,a2]]) else (if b < 135 then [[a5,a4,a3,a1,a6,x6]] else []))) else (if b < 140 then (if b < 138 then (if b < 137 then [[b3,a5,l3,a3,a6,a2],[a5,l3,a3,a7,a6,a2],[a5,a4,a3,b5,h1,a6],[a5,a4,a3,e7,c3,a6],[a5,a4,a3,a1,a6,x9],[a5,a29,a3,a1,a6,a2],[a5,l8,a3,a1,a2,d0],[a5,a3,c6,a1,a2,o3]] else [[a4,n3,a3,a1,a6,a2]]) else (if b < 139 then [[a5,a4,a3,a1,a69,a2],[a5,a4,a3,a1,o3,b8]] else [])) else (if b < 142 then (if b < 141 then [] else []) else (if b < 143 then [[a5,a4,a3,a1,a6,g8]] else [[a5,a4,a3,b0,a2,o3],[a5,d2,a3,a1,i9,a6]])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[a5,a4,z8,a1,a6,a2],[n4,a4,a3,a1,a2,d0],[a4,a3,c8,a1,o4,a2]] else [[g0,a5,l4,a3,a6,a2],[a5,a4,a3,a1,a2,a70],[a5,a4,j4,a1,a6,b8]]) else (if b < 147 then [[a5,a4,a3,e7,a6,b8]] else [[a5,a4,a3,d8,a6,a2]])) else (if b < 150 then (if b < 149 then [[a5,a4,a3,a1,a67,a2]] else []) else (if b < 151 then [[g0,a5,a4,a3,a6,b8]] else []))) else (if b < 156 then (if b < 154 then (if b < 153 then [] else [[a5,a4,a3,g5,a6,b8],[a5,l5,a3,a1,a6,b8]]) else (if b < 155 then [] else [])) else (if b < 158 then (if b < 157 then [[a5,l8,a3,a1,a6,a2],[m9,d2,a3,a1,a6,a2]] else []) else (if b < 159 then [[a5,a4,a3,f0,a6,b8],[a5,a4,a3,q4,a6,a2],[a5,l5,a3,b0,a6,a2],[a5,d2,a3,a1,a6,i8]] else [[a5,a30,a3,a1,a6,a2],[a5,a4,a3,b0,a6,h6],[a5,a4,j9,b0,a6,a2]]))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [] else [[g0,a5,c5,a3,a6,a2]]) else (if b < 163 then [[a58,a4,a3,a1,a6,a2]] else [[a5,a4,a19,a1,a6,a2]])) else (if b < 166 then (if b < 165 then [[a5,a4,a3,w5,a6,a2],[a5,d2,a3,a1,h1,a6],[n4,a4,a3,a1,a6,a2]] else []) else (if b < 167 then [[a5,l3,a3,f0,a6,a2]] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else []) else (if b < 171 then [[a5,a3,a1,a2,c0,o3]] else [[a5,a4,a1,a6,k1,i1],[a5,a4,a1,a6,d0,b8],[a5,d2,a3,a1,a6,b8]])) else (if b < 174 then (if b < 173 then [] else []) else (if b < 175 then [[l7,a3,c8,a1,a6,a2],[n3,a3,c6,a1,a6,a2]] else [])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [[a5,a4,a3,a1,a6,h9],[a5,d2,a3,b0,a6,a2],[a4,n3,a3,a1,a6,b8]] else [[a5,a4,a3,a1,z4,a6],[a4,a56,a3,a1,a6,a2]]) else (if b < 179 then [[a5,d2,a3,f7,a6,a2]] else [[n2,d2,a3,a1,a6,a2]])) else (if b < 182 then (if b < 181 then [[a5,a4,l0,a1,d6,a2],[a5,a4,c8,a1,o4,a2],[a5,a4,a1,j6,a6,b8]] else [[a4,n3,a3,b0,a6,a2]]) else (if b < 183 then [[a5,a3,a1,a28,a6,a2]] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [] else []) else (if b < 187 then [[a5,a4,a3,d8,a6,b8],[a5,a4,a3,b0,a6,g8],[a5,a4,a16,a1,a6,a2]] else [[a5,a4,k7,a1,a6,b8]])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [] else [[g0,d2,a3,c8,a6,a2],[a5,a4,a3,h1,a6,a8],[a5,a4,a3,e6,a6,a2]])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [[a5,a4,k7,b0,a6,a2]] else [[a5,a4,a3,a1,a6,x8]]) else (if b < 195 then [] else [[a5,a4,a3,a1,a6,z1],[a5,d2,a3,f3,a6,a2],[a5,l8,a3,a1,a6,b8]])) else (if b < 198 then (if b < 197 then [] else [[a5,a4,a1,a6,a2,k1],[a5,a45,a3,a1,a6,a2]]) else (if b < 199 then [[d3,a5,a3,a1,a2,o3],[a5,l9,a3,a1,a6,a2],[a5,a4,a3,a7,a6,h0],[a5,a4,a3,e1,a6,a2]] else []))) else (if b < 204 then (if b < 202 then (if b < 201 then [[a5,a4,a12,a1,a6,a2],[a5,l8,a3,b0,a6,a2]] else [[a5,a4,a3,a1,o4,a2],[a55,a4,a3,a1,a6,a2]]) else (if b < 203 then [[a5,a4,a3,a1,a6,y5]] else [[n4,a4,a3,a1,a6,b8]])) else (if b < 206 then (if b < 205 then [[a5,a36,a3,a1,a6,a2]] else []) else (if b < 207 then [] else [[a5,a4,a3,v7,a6,a2]])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [[n4,a4,a3,b0,a6,a2],[n3,a3,a1,a6,a2,c0]] else []) else (if b < 211 then [] else [])) else (if b < 214 then (if b < 213 then [[d2,c8,a1,a6,a2,d0]] else []) else (if b < 215 then [[a5,a4,a3,a1,a6,h3]] else [[a5,a4,a3,b4,h1,a6],[a5,a4,b0,a6,d0,b8],[a5,d2,a3,b0,a6,b8]]))) else (if b < 220 then (if b < 218 then (if b < 217 then [[a5,a4,a3,u9,a6,a2]] else []) else (if b < 219 then [[a59,a4,a3,a1,a6,a2],[a4,a3,a1,n1,a6,a2]] else [[a5,a4,a3,v3,a6,a2],[a5,a4,a17,a1,a6,a2]])) else (if b < 222 then (if b < 221 then [[a5,a4,a3,v8,a6,a2],[a5,a4,a3,b0,a6,h9]] else []) else (if b < 223 then [[a5,a4,a3,a1,a73,a2]] else [[a5,a4,a3,h1,e6,a6]]))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [] else []) else (if b < 227 then [] else [[a5,a4,a3,g6,a6,a2]])) else (if b < 230 then (if b < 229 then [] else [[a4,a3,a1,i9,n1,a6]]) else (if b < 231 then [[a5,a4,a3,v1,a6,a2],[a5,a4,a3,e6,a6,b8]] else [[a5,l7,a3,a1,a6,a2]]))) else (if b < 236 then (if b < 234 then (if b < 233 then [[a5,a44,a3,a1,a6,a2]] else [[a5,a4,k4,a1,a6,b8],[a5,a4,a3,u4,a6,a2]]) else (if b < 235 then [[a5,a4,a3,a1,a6,s1]] else [])) else (if b < 238 then (if b < 237 then [[d3,n3,a3,a1,a6,a2],[a5,a4,a1,o0,d0,b8],[a5,a4,a1,a6,k1,b8],[a5,a43,a3,a1,a6,a2],[a5,d2,a3,a1,a2,o3]] else [[a5,l9,a3,a1,a6,b8],[a5,a4,a3,e1,a6,b8]]) else (if b < 239 then [[a5,a4,a3,g6,i9,a6],[a5,a4,a3,u6,a6,a2],[a51,a4,a3,a1,a6,a2]] else [[a5,a26,a3,a1,a6,a2]])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [[a5,a4,a3,a1,a68,a2],[a5,a4,a3,a1,o4,b8],[a5,a35,a3,a1,a6,a2],[a57,a4,a3,a1,a6,a2]] else [[a5,a4,b0,a6,a2,k1]]) else (if b < 243 then [[c1,a5,a4,a1,a6,k1],[a5,l9,a3,b0,a6,a2]] else [])) else (if b < 246 then (if b < 245 then [[a5,a4,a1,z9,a6,a2],[a5,d2,a3,e7,a6,a2]] else [[a5,a4,a3,b0,o4,a2],[a5,a4,l0,a1,a6,a2],[a5,a63,a3,a1,a6,a2]]) else (if b < 247 then [[a54,a4,a3,a1,a6,a2],[a4,a3,a1,a50,a6,a2]] else [[a5,a32,a3,a1,a6,a2]]))) else (if b < 252 then (if b < 250 then (if b < 249 then [[g0,a5,d2,a3,a6,a2],[a5,c5,a3,e1,a6,a2]] else [[a5,a4,a3,a1,a6,y3],[a5,a4,a3,a6,a2,p9]]) else (if b < 251 then [[a5,a39,a3,a1,a6,a2]] else [[a5,a37,a3,a1,a6,a2],[a5,d2,a3,g5,a6,a2],[a5,a3,a1,a6,l6,a2]])) else (if b < 254 then (if b < 253 then [[a5,a4,a3,a1,a6,a2],[a5,d2,a3,a1,a6,h6]] else []) else (if b < 255 then [[a5,a4,a3,a1,a6,y6],[a5,a4,a3,v5,a6,a2]] else (if b < 256 then [] else [[g0,a5,a3,a6,a2,d4],[a5,d2,a3,f0,a6,a2]])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer6 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [[a5,a4,a3,a1,a6,a2,m2]] else [[i7,a5,a4,a3,a1,a6,b8]]) else (if b < 3 then [] else [[k6,a5,a4,a3,a1,a6,a2]])) else (if b < 6 then (if b < 5 then [[a5,a4,a3,a1,a6,g7,a2]] else []) else (if b < 7 then [[a5,a4,a3,a1,i9,a6]] else [[c7,a5,a4,a3,f3,a6,a2],[a5,a4,a3,b5,a1,a6,a2]]))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else []) else (if b < 11 then [[a5,a4,a3,a1,a6,a2,l2],[a4,c8,a1,d6,a2,d0]] else [[a5,a4,k8,a3,a1,a6,a2]])) else (if b < 14 then (if b < 13 then [] else []) else (if b < 15 then [[d5,a5,a4,a3,a1,a6,i8]] else [[a5,a4,a3,a1,a6,a2,c4]])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [] else [[a5,a4,a3,a1,a6,a2,i6],[n3,d2,a3,a1,a6,a2]]) else (if b < 19 then [] else [])) else (if b < 22 then (if b < 21 then [] else [[a5,a4,a3,a7,a1,c3,a6]]) else (if b < 23 then [] else [[a5,a4,a3,b0,a6,d6,a2]]))) else (if b < 28 then (if b < 26 then (if b < 25 then [[a5,a4,a3,a1,a6,a2,d0]] else []) else (if b < 27 then [[a5,d2,a3,a1,a6,a2,i3]] else [[d5,a5,a4,a3,a1,a6,b8],[a5,a4,a3,a1,h1,a6]])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [[b1,a5,c5,a3,a1,a6,a2]] else []))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [[d5,a5,a4,a3,b0,a6,a2]] else [[a5,a4,a3,a1,j6,a6,a2]]) else (if b < 35 then [[a5,a4,a3,a1,a6,b8]] else [])) else (if b < 38 then (if b < 37 then [] else []) else (if b < 39 then [] else [[a5,a4,a3,b0,a6,a2]]))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else []) else (if b < 43 then [[a5,l3,a3,a1,a6,a2]] else [[d1,a5,a4,a3,a1,a6,a2]])) else (if b < 46 then (if b < 45 then [[a5,c9,d2,a3,a1,a6,a2],[a5,a4,a3,a1,c3,a6,c4]] else []) else (if b < 47 then [] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else []) else (if b < 51 then [] else [])) else (if b < 54 then (if b < 53 then [] else []) else (if b < 55 then [[a5,a4,a3,a1,a6,a2,h7]] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [[a5,a4,a3,a1,a6,a2,g3]] else [[d3,a5,a4,a3,a1,a2,d4],[b1,a5,a4,a3,b2,a6,a2],[d1,a4,d2,a3,a1,a6,a2],[a5,c5,a4,c6,a1,a6,a2],[a5,b9,a4,a3,a1,a6,c0],[a5,a4,c8,b0,a6,b8]]) else (if b < 59 then [] else [[p2,a5,a4,a3,a1,a6,a2],[a5,a4,a3,b0,a6,a2,c4]])) else (if b < 62 then (if b < 61 then [] else []) else (if b < 63 then [[a5,a4,a3,a1,a6,a2,a8]] else [])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [[c7,a5,a4,a3,a1,a6,h6]] else []) else (if b < 67 then [] else [[a5,a4,a3,a1,f5,a6,a2]])) else (if b < 70 then (if b < 69 then [[a5,c9,l8,a3,a1,a6,a2]] else [[a5,c5,a4,a3,a1,a6,h3]]) else (if b < 71 then [[d5,a5,m1,a3,a1,a6,a2]] else []))) else (if b < 76 then (if b < 74 then (if b < 73 then [] else []) else (if b < 75 then [] else [])) else (if b < 78 then (if b < 77 then [[c9,n4,a4,a3,a1,a6,a2]] else []) else (if b < 79 then [[a5,a4,a3,a1,g1,a6,a2],[a5,a4,a3,a1,a6,a2,k9]] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [] else [[h5,a5,a4,a3,a1,a6,a2],[c7,a5,d2,a3,a1,a6,a2]]) else (if b < 83 then [[i2,a5,a4,a3,a1,a6,a2]] else [])) else (if b < 86 then (if b < 85 then [] else [[a5,b9,a4,a3,a1,a6,a2]]) else (if b < 87 then [[a5,a4,k4,a3,a1,a6,a2],[a5,a4,a3,a1,b4,a6,a2],[a5,l3,a3,b0,a6,a2]] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [[a5,c9,a4,a3,a1,a6,h9]] else []) else (if b < 91 then [] else [])) else (if b < 94 then (if b < 93 then [] else [[a5,a4,a3,a1,a6,b8,h7]]) else (if b < 95 then [[a5,a4,a3,c6,a1,a6,a2]] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else []) else (if b < 99 then [] else [[m5,a5,a4,a3,b0,a6,a2],[a5,a4,a3,a1,a2,o3]])) else (if b < 102 then (if b < 101 then [[a9,a5,a4,a3,a1,a6,a2]] else []) else (if b < 103 then [] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else [[a5,b7,a4,a3,a1,a6,a2],[a5,a4,a3,a1,a6,a2,s4]]) else (if b < 107 then [] else [[d5,a5,a4,a3,g5,a6,a2],[a5,c5,a4,a3,a1,a6,a2],[a5,a4,a3,e7,a6,a2]])) else (if b < 110 then (if b < 109 then [[a5,a4,a3,a1,a6,a2,p4]] else [[a5,a4,a3,a1,o0,a6,a2]]) else (if b < 111 then [] else [[a5,a4,a3,b0,f5,a6,a2]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else [[a5,l1,a4,a3,a1,a6,a2]]) else (if b < 115 then [] else [])) else (if b < 118 then (if b < 117 then [] else []) else (if b < 119 then [[f6,a5,a4,a3,a1,a6,a2]] else []))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else []) else (if b < 123 then [] else [[a5,a4,a3,c8,a1,a6,a2]])) else (if b < 126 then (if b < 125 then [[a5,a4,a3,c3,e6,a6,a2]] else [[d5,a5,d2,a3,a1,a6,a2]]) else (if b < 127 then [[g4,a5,a4,a3,a1,a6,a2]] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [[o7,a5,a4,a3,a1,a6,a2],[e0,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a1,a6,a2,c0]] else []) else (if b < 131 then [[a5,a4,a3,a1,a6,a2,i1],[a5,a4,a1,c3,a6,a2,k1]] else [])) else (if b < 134 then (if b < 133 then [[p1,a5,a4,a3,a1,a6,a2],[a5,d2,a3,k5,a1,a6,a2],[a5,d2,a3,a1,a6,a2]] else []) else (if b < 135 then [] else [[a5,a4,a3,a1,a6,a2,c2]]))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else [[a5,a4,a3,l0,a1,a6,a2],[a5,d2,a3,a1,a6,a2,m2],[a4,n3,a3,a1,a6,a2]]) else (if b < 139 then [[f2,a5,a4,a3,a1,a6,a2]] else [])) else (if b < 142 then (if b < 141 then [[k6,a5,d2,a3,a1,a6,a2]] else []) else (if b < 143 then [] else [])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[a5,c5,a3,c6,a1,a6,a2]] else [[a5,h2,a4,a3,a1,a6,a2]]) else (if b < 147 then [[a5,c5,a4,a3,a1,a6,b8],[a5,a4,a3,a1,a6,a2,i3]] else [])) else (if b < 150 then (if b < 149 then [[e3,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a1,o0,a6,b8]] else []) else (if b < 151 then [[c7,a5,a4,a3,a1,o4,a2]] else [[a5,c5,a4,a3,b0,a6,a2],[a4,a3,a1,c3,n1,a6,a2]]))) else (if b < 156 then (if b < 154 then (if b < 153 then [[a5,a4,a3,a1,f1,a6,a2]] else []) else (if b < 155 then [[a5,a4,a3,a1,a6,a2,t8]] else [[a9,a5,a4,a1,b0,a6,a2],[b1,a5,a3,a1,b2,a6,a2],[b3,a4,a3,a1,b4,a6,a2],[a5,a4,a3,b5,a1,b6,a2],[a5,a4,a3,a7,a1,a6,a8]])) else (if b < 158 then (if b < 157 then [[d3,a5,a4,a3,a1,a6,a2],[c1,a4,a3,a1,a6,a2,c2],[a5,b7,a4,a1,a6,a2,b8],[a5,b9,a3,a1,a6,a2,c0]] else [[a5,o5,a4,a3,a1,a6,a2]]) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [[a5,a4,a3,a1,a6,a2,e8]] else []) else (if b < 163 then [] else [[m0,a5,a4,a3,a1,a6,a2]])) else (if b < 166 then (if b < 165 then [[a5,c9,a4,a3,a1,a6,a2],[n4,a4,a3,a1,a6,a2]] else []) else (if b < 167 then [] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else [[a5,a4,a3,a1,a6,b8,i1]]) else (if b < 171 then [[g4,a5,a4,a3,b0,a6,a2]] else [])) else (if b < 174 then (if b < 173 then [[a5,a4,a3,b0,a6,a2,c0]] else []) else (if b < 175 then [] else [])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [[a5,d2,a3,b0,a6,a2]] else []) else (if b < 179 then [[a5,c5,a3,a1,a6,a2,c0],[a5,a4,a3,a1,a6,a2,s6]] else [])) else (if b < 182 then (if b < 181 then [[c7,a5,l7,a3,a1,a6,a2]] else []) else (if b < 183 then [[a5,a4,a3,a1,a6,a2,e2]] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [[a5,a3,a1,c3,a6,l6,a2]] else [[a5,a4,a3,a1,c3,a6,a2]]) else (if b < 187 then [[i4,a5,a4,a3,a1,a6,a2]] else [])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [[a5,a4,a3,a1,a6,a2,f8]] else [])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [[a5,a4,a3,a1,a6,b6,a2]] else []) else (if b < 195 then [[n5,a5,a4,a3,a1,a6,a2],[a5,a4,d2,a3,a1,a6,a2]] else [[a5,a4,a3,a1,a6,a2,b8],[a5,a4,a3,a1,a6,a2,q3]])) else (if b < 198 then (if b < 197 then [[a5,a4,a3,a1,a6,a2,q6],[a5,a4,a3,b0,f1,a6,a2]] else [[a5,a4,a3,a1,a6,a2,e4],[a5,a4,a1,a6,a2,k1]]) else (if b < 199 then [[a5,a4,a3,e1,a6,a2]] else [[a5,a4,a3,a1,b0,a6,a2]]))) else (if b < 204 then (if b < 202 then (if b < 201 then [[g2,a5,a4,a3,a1,a6,a2]] else [[c7,a5,a4,a3,a1,a6,a2],[c1,a5,a4,a3,a1,a6,a2]]) else (if b < 203 then [[a5,a4,a3,a1,a6,a2,d4]] else [[a5,c9,a4,a3,a1,a6,b8]])) else (if b < 206 then (if b < 205 then [] else [[a5,a4,a3,a1,a6,a2,h4]]) else (if b < 207 then [] else [])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [[a5,c9,a4,a3,b0,a6,a2]] else [[a5,a4,a3,a1,a6,a2,r2],[a5,a4,a3,a1,a6,a2,t1]]) else (if b < 211 then [[d7,a5,a4,a3,a1,a6,a2],[a5,c9,a4,a3,f7,a6,a2]] else [[a5,c5,a4,a3,a1,a2,o3],[a5,a4,a3,a1,o2,a6,a2],[a5,a4,a3,a1,a6,a2,d9]])) else (if b < 214 then (if b < 213 then [] else []) else (if b < 215 then [] else [[f9,a5,a4,a3,a1,a6,a2],[a5,d2,a3,a1,g1,a6,a2],[a5,a4,b0,a6,d0,b8]]))) else (if b < 220 then (if b < 218 then (if b < 217 then [] else [[a5,a4,a3,a1,c3,h1,a6]]) else (if b < 219 then [[a4,a3,a1,n1,a6,a2]] else [[i7,a5,a4,a3,a1,a6,a2]])) else (if b < 222 then (if b < 221 then [[t0,a5,a4,a3,a1,a6,a2],[s3,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a1,a6,a2,s9]] else []) else (if b < 223 then [[k3,a5,a4,a3,a1,a6,a2]] else [[a5,k4,d2,a3,a1,a6,a2]]))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [[a5,a4,a3,a1,c3,a6,b8]] else [[a5,a4,a3,a1,a6,a2,j0]]) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [] else []) else (if b < 231 then [[b1,e3,a5,a4,a3,a6,a2]] else [[a5,c5,a4,a3,f0,a6,a2],[a5,a4,a3,a1,a6,b6,b8]]))) else (if b < 236 then (if b < 234 then (if b < 233 then [[a5,a4,a3,a1,b2,a6,a2]] else []) else (if b < 235 then [[a5,a4,a3,b0,a6,a2,f8]] else [])) else (if b < 238 then (if b < 237 then [[a5,a4,a3,a1,a6,d6,a2],[a5,a4,a3,b0,a6,b6,a2]] else [[g2,a5,a4,a3,a6,b6,a2],[b1,a5,a4,a3,a1,a6,a2]]) else (if b < 239 then [[d5,a5,a4,l0,a1,a6,a2]] else [])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [[h8,a5,a4,a3,a1,a6,a2],[e9,a5,a4,a3,a1,a6,a2],[c7,a5,a4,a3,a1,a6,b8]] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [[a5,c5,d2,a3,a1,a6,a2],[a5,a4,a3,a1,a6,b8,h4]] else [[d5,a5,a4,a3,a1,a6,a2],[c7,a5,a4,a3,b0,a6,a2],[a5,a4,l0,a1,a6,a2]]) else (if b < 247 then [[a5,a4,a3,e5,a1,a6,a2]] else []))) else (if b < 252 then (if b < 250 then (if b < 249 then [[g0,a5,d2,a3,a6,a2]] else [[b3,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a7,a1,a6,a2],[a5,a4,a3,a1,a6,a2,p5],[c5,a4,n3,a3,a1,a6,a2]]) else (if b < 251 then [[g2,a5,c5,a3,a1,a6,a2],[a5,a4,a3,a1,a6,b8,d9]] else [[r0,a5,a4,a3,a1,a6,a2]])) else (if b < 254 then (if b < 253 then [[a0,a5,a4,a3,a1,a6,a2],[a5,a4,a3,k5,a1,a6,a2],[a5,a4,a3,a1,a6,a2]] else []) else (if b < 255 then [[o9,a5,a4,a3,a1,a6,a2]] else (if b < 256 then [[a5,a4,a3,b0,a6,a2,d9]] else [[o8,a5,a4,a3,a1,a6,a2]])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer7 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [[a5,a4,a3,a1,a6,a2,m2]] else []) else (if b < 3 then [] else [[k6,a5,a4,a3,a1,a6,a2],[a5,a4,c8,a1,a6,a2,d0],[a5,d2,a3,c8,a1,a6,a2]])) else (if b < 6 then (if b < 5 then [[a5,a4,a3,a1,a6,g7,a2]] else []) else (if b < 7 then [] else [[a5,a4,a3,b5,a1,a6,a2]]))) else (if b < 12 then (if b < 10 then (if b < 9 then [[a5,a4,a3,a1,a6,d6,a2,d0],[a5,d2,a3,a1,a6,a2,c0]] else [[b1,a5,a4,a3,a1,a6,a2,d0]]) else (if b < 11 then [[a5,a4,a3,a1,a6,a2,l2]] else [[d3,a5,c5,a4,a3,a1,a6,a2]])) else (if b < 14 then (if b < 13 then [[a9,a5,c9,a4,a3,a1,a6,a2]] else []) else (if b < 15 then [[a5,a4,a3,a1,b2,a6,b8]] else [[a5,a4,a3,a1,a6,a2,c4],[a5,d2,a3,a1,a6,a2,c2]])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [[a5,a3,a1,a6,a2,c0,d4]] else [[d5,a5,a4,a3,a1,a6,a2,d0],[a5,c9,b7,a4,a3,a1,a6,a2],[b1,a5,a4,a3,a6,b6,a2],[a5,a4,a3,a1,a6,a2,i6]]) else (if b < 19 then [[a5,a4,a3,a1,a6,d6,b8]] else [[a5,c9,c5,a4,a3,a1,a6,a2],[a5,a4,a3,a1,b4,c3,a6,a2],[b1,a5,a4,a3,a1,a6,b8],[a5,a4,a3,b2,b0,a6,a2]])) else (if b < 22 then (if b < 21 then [] else [[b3,a5,a4,a3,a1,a6,a2,d0],[a5,a4,a3,a7,a1,c3,a6]]) else (if b < 23 then [] else [[a5,a4,a3,b0,a6,d6,a2]]))) else (if b < 28 then (if b < 26 then (if b < 25 then [[b1,a5,a4,a3,b0,a6,a2],[a5,a4,a3,a1,a6,a2,d0]] else []) else (if b < 27 then [] else [[d5,a5,a4,a3,a1,a6,b8]])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [[b1,a5,c5,a3,a1,a6,a2]] else [[b3,a5,a4,a3,a1,a6,b8],[a5,a4,a3,a7,a1,a6,b8]]))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [[d5,a5,a4,a3,b0,a6,a2]] else []) else (if b < 35 then [[a5,a4,a3,a1,a6,b8]] else [[a5,c9,a4,a3,c8,a1,a6,a2]])) else (if b < 38 then (if b < 37 then [[d3,a5,d2,a3,a1,a6,a2],[b3,a5,a4,a3,b0,a6,a2],[a5,a4,a3,a7,b0,a6,a2]] else []) else (if b < 39 then [[a5,b7,a4,a3,a1,c3,a6,a2]] else [[a5,a4,a3,b0,a6,a2]]))) else (if b < 44 then (if b < 42 then (if b < 41 then [[a5,c9,a4,a3,a1,a6,a2,c0],[a5,c5,a4,a3,a1,c3,a6,a2]] else []) else (if b < 43 then [[a9,a5,a4,d2,a3,a1,a6,a2]] else [[d1,a5,a4,a3,a1,a6,a2]])) else (if b < 46 then (if b < 45 then [[d5,a4,a3,a1,a6,d6,a2],[d3,a5,a3,a1,a6,a2,d4],[a5,c9,a4,a1,a6,a2,d0],[a5,c9,d2,a3,a1,a6,a2],[a5,a4,a3,b5,a6,b6,a2],[a5,a4,a3,a1,c3,a6,c4]] else []) else (if b < 47 then [[a5,a4,a3,b5,a1,a6,b8]] else [[a5,b7,a4,d2,a3,a1,a6,a2],[a5,c5,a4,a3,a1,a6,b6,a2]])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else [[a9,c7,a5,a4,a3,a1,a6,a2]]) else (if b < 51 then [[a5,c5,a4,a3,a1,a6,a2,b8]] else [[a5,a4,a3,b5,b0,a6,a2]])) else (if b < 54 then (if b < 53 then [] else []) else (if b < 55 then [[c7,a5,b7,a4,a3,a1,a6,a2],[a5,c5,a4,a3,a1,b0,a6,a2],[a5,a4,a3,a1,a6,a2,h7],[a5,a4,a3,a1,a6,c4,b8]] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [[c7,a5,c5,a4,a3,a1,a6,a2],[c1,a5,c5,a4,a3,a1,a6,a2],[a5,a4,a3,c8,a1,c3,a6,a2],[a5,a4,a3,a1,a6,a2,g3]] else []) else (if b < 59 then [] else [[a5,a4,a3,b0,a6,a2,c4]])) else (if b < 62 then (if b < 61 then [] else []) else (if b < 63 then [[a5,a4,a3,a1,a6,a2,a8]] else [[a5,a4,a3,a1,a6,d0,b8]])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else [[a5,d2,a3,a1,c3,a6,a2]]) else (if b < 67 then [] else [[a5,a4,a3,a1,f5,a6,a2]])) else (if b < 70 then (if b < 69 then [[a5,a4,a3,b0,a6,a2,d0]] else []) else (if b < 71 then [] else []))) else (if b < 76 then (if b < 74 then (if b < 73 then [[c7,a5,a4,a3,c8,a1,a6,a2],[a5,d2,a3,a1,a6,b6,a2]] else []) else (if b < 75 then [[b1,b3,a5,a4,a3,a6,a2],[b1,a5,a4,a3,a7,a6,a2]] else [[a5,a4,a1,a6,a2,d0,b8],[a5,d2,a3,a1,a6,a2,b8],[d2,a3,c8,a1,a6,a2]])) else (if b < 78 then (if b < 77 then [] else [[c7,a5,a4,a3,a1,a6,a2,c0]]) else (if b < 79 then [[a5,a4,a3,a1,g1,a6,a2],[a5,a4,a3,a1,a6,a2,k9],[a5,a4,a3,b0,a6,b8]] else [[a5,d2,a3,a1,b0,a6,a2]])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [] else [[h5,a5,a4,a3,a1,a6,a2],[c7,a5,d2,a3,a1,a6,a2],[c1,a5,d2,a3,a1,a6,a2]]) else (if b < 83 then [[i2,a5,a4,a3,a1,a6,a2],[d1,a5,a4,a3,a1,a6,b8],[a5,d2,a3,a1,a6,a2,d4]] else [])) else (if b < 86 then (if b < 85 then [] else [[a5,b9,a4,a3,a1,a6,a2]]) else (if b < 87 then [[a5,a4,a3,a1,b4,a6,a2]] else [[d1,a5,a4,a3,b0,a6,a2]]))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else []) else (if b < 91 then [] else [[a5,c5,a4,a3,a1,a6,d6,a2]])) else (if b < 94 then (if b < 93 then [] else []) else (if b < 95 then [[a5,a4,a3,c6,a1,a6,a2]] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else [[a5,c9,a4,a3,a1,c3,a6,a2]]) else (if b < 99 then [] else [[a5,a4,a3,a6,b6,a2,a8]])) else (if b < 102 then (if b < 101 then [[d5,a5,c5,a4,a3,a1,a6,a2],[a9,a5,a4,a3,a1,a6,a2]] else [[b3,a5,a4,a3,b5,a6,a2],[a5,a4,a3,b5,a7,a6,a2],[a5,a4,a3,a1,a6,a8,b8]]) else (if b < 103 then [] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [[b3,a5,c5,a4,a3,a1,a6,a2],[a5,c5,a4,a3,a7,a1,a6,a2]] else [[a5,b7,a4,a3,a1,a6,a2]]) else (if b < 107 then [[a5,c9,a4,d2,a3,a1,a6,a2],[a5,a4,a3,b0,a6,a2,a8]] else [[a5,a4,a3,c8,a1,a6,d6,a2],[a5,c5,a4,a3,a1,a6,a2]])) else (if b < 110 then (if b < 109 then [] else []) else (if b < 111 then [] else [[a5,c9,a4,a3,a1,b0,a6,a2]])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [[a5,d2,a3,a1,b2,a6,a2]] else [[c7,a5,c9,a4,a3,a1,a6,a2]]) else (if b < 115 then [] else [])) else (if b < 118 then (if b < 117 then [[a5,d2,a3,a1,a6,d6,a2]] else [[b1,a5,d2,a3,a1,a6,a2]]) else (if b < 119 then [[f6,a5,a4,a3,a1,a6,a2]] else []))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else [[d5,a5,a4,a3,a1,a6,a2,c0]]) else (if b < 123 then [] else [[a5,a4,a3,c8,a1,a6,a2],[a5,a4,a3,b4,a6,b6,a2]])) else (if b < 126 then (if b < 125 then [[a5,b9,a4,a3,a1,a6,b8]] else [[d5,a5,d2,a3,a1,a6,a2],[b1,a5,a3,a1,a6,a2,d4],[a5,a4,a3,a1,b4,a6,b8]]) else (if b < 127 then [[g4,a5,a4,a3,a1,a6,a2]] else [[a5,c5,a4,a3,a1,a6,a2,c4],[a5,a4,d2,a3,a1,c3,a6,a2]]))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [[e0,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a1,a6,a2,c0]] else [[b3,a5,d2,a3,a1,a6,a2],[a5,b9,a4,a3,b0,a6,a2],[a5,d2,a3,a7,a1,a6,a2]]) else (if b < 131 then [[a5,a4,a3,a1,a6,a2,i1],[a5,a4,a3,b4,b0,a6,a2]] else [])) else (if b < 134 then (if b < 133 then [[a5,a4,a3,a1,b0,c3,a6,a2],[a5,d2,a3,a1,a6,a2]] else [[a5,a4,a3,c6,a1,a6,b8]]) else (if b < 135 then [[c7,a5,a4,a3,a1,c3,a6,a2],[c1,a5,a4,a3,a1,c3,a6,a2],[a5,a4,d2,a3,a1,a6,b6,a2]] else [[a5,a4,a3,a1,a6,a2,c2]]))) else (if b < 140 then (if b < 138 then (if b < 137 then [[a5,c5,a4,a3,a1,a6,a2,d0]] else [[a5,a4,d2,a3,a1,a6,a2,b8],[a4,d2,a3,c8,a1,a6,a2]]) else (if b < 139 then [[f2,a5,a4,a3,a1,a6,a2],[a5,a4,a3,c6,b0,a6,a2]] else [[a9,a5,a4,a3,a1,a6,b8]])) else (if b < 142 then (if b < 141 then [] else [[c7,a5,a4,a3,a1,a6,b6,a2],[a5,a4,d2,a3,a1,b0,a6,a2]]) else (if b < 143 then [] else [[c7,a5,a4,d2,a3,a1,a6,a2]])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [[a9,a5,a4,a3,b0,a6,a2],[c7,a4,a3,c8,a1,a6,a2],[a5,c9,a4,a3,a1,a2,d0],[a5,b7,a4,a3,a1,a6,b8],[a5,c5,a3,c6,a1,a6,a2],[a5,d2,a3,b5,a1,a6,a2]] else [[a5,a4,a3,a1,a6,a2,d4,b8],[a5,h2,a4,a3,a1,a6,a2]]) else (if b < 147 then [[a5,c5,a4,a3,a1,a6,b8],[a5,a4,a3,a1,a6,a2,i3]] else [])) else (if b < 150 then (if b < 149 then [[c7,a5,a4,a3,a1,b0,a6,a2],[c1,a5,a4,a3,a1,b0,a6,a2],[a5,c9,a4,a3,a1,a6,d6,a2],[e3,a5,a4,a3,a1,a6,a2]] else [[a5,b7,a4,a3,b0,a6,a2]]) else (if b < 151 then [[c7,c1,a5,a4,a3,a1,a6,a2]] else [[a5,c5,a4,a3,b0,a6,a2]]))) else (if b < 156 then (if b < 154 then (if b < 153 then [[a5,a4,a3,c8,a1,a6,a2,d0],[a5,a4,a3,a1,f1,a6,a2],[a5,d2,a3,a1,a6,a2,c4]] else []) else (if b < 155 then [] else [])) else (if b < 158 then (if b < 157 then [[d3,a5,a4,a3,a1,a6,a2],[b3,a5,a4,a3,a6,a2,a8],[a5,a4,a3,a7,a6,a2,a8],[a5,a4,a3,a1,c3,a2,c4]] else [[d5,a5,c9,a4,a3,a1,a6,a2]]) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [[a5,a4,a3,a1,a6,a2,e8]] else [[a5,d2,a3,a1,a6,a2,d0]]) else (if b < 163 then [[a5,a4,a3,c8,a1,a6,b8]] else [[m0,a5,a4,a3,a1,a6,a2]])) else (if b < 166 then (if b < 165 then [[a5,a4,a3,a1,a6,a2,c2,d0],[a5,c9,a4,a3,a1,a6,a2]] else []) else (if b < 167 then [] else [[a5,a4,a3,c8,b0,a6,a2],[a5,a4,a3,a1,a6,c0,b8]]))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else [[a5,a4,a3,a1,c3,a6,d6,a2]]) else (if b < 171 then [] else [[a5,a4,a1,a6,d0,b8],[a5,d2,a3,a1,a6,b8]])) else (if b < 174 then (if b < 173 then [[a5,a4,a3,b0,a6,a2,c0]] else []) else (if b < 175 then [[a5,a4,a3,a1,a6,c2,b8]] else [])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [[a5,d2,a3,b0,a6,a2]] else []) else (if b < 179 then [[d5,a5,a4,a3,a1,c3,a6,a2],[a5,c5,a3,a1,a6,a2,c0]] else [[a5,a4,a3,a1,a6,d6,a2,b8],[a5,a4,a3,b0,a6,a2,c2],[a4,a3,c8,a1,a6,d6,a2]])) else (if b < 182 then (if b < 181 then [[d5,a5,a4,a3,a1,d6,a2],[d1,a5,d2,a3,a1,a6,a2],[c7,a5,a4,c8,a1,a6,a2],[c1,a5,a4,a3,a1,a6,c2],[b3,a5,a4,a3,b4,a6,a2],[a5,a4,a3,a7,b4,a6,a2]] else []) else (if b < 183 then [[b3,a5,a4,a3,a1,c3,a6,a2],[a5,a4,a3,a7,a1,c3,a6,a2],[a5,a4,a3,a1,a6,a2,e2],[a5,a4,a3,a1,a2,d4,d0]] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [] else [[c7,a5,a4,a3,a1,a6,d6,a2],[a5,a4,a3,a1,c3,a6,a2]]) else (if b < 187 then [[i4,a5,a4,a3,a1,a6,a2]] else [[d5,a5,a4,d2,a3,a1,a6,a2]])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [[a5,a4,a3,a1,a6,a2,f8]] else [[a4,a3,a1,a6,d6,a2,c2]])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [[d5,a5,a4,a3,a1,b0,a6,a2],[b3,a5,a4,a3,a1,a6,a2,b8],[a5,a4,a3,a1,a6,b6,a2]] else [[a5,c9,a4,a3,a1,a6,a2,d0]]) else (if b < 195 then [[d5,c7,a5,a4,a3,a1,a6,a2],[d5,c1,a5,a4,a3,a1,a6,a2],[a5,a4,d2,a3,a1,a6,a2]] else [[d3,a5,a4,a3,a1,a6,b8],[a5,a4,a3,a1,a6,a2,b8]])) else (if b < 198 then (if b < 197 then [] else [[a5,a4,a3,b5,a1,c3,a6,a2],[a5,a4,a3,a1,a6,a2,e4]]) else (if b < 199 then [[c7,b3,a5,a4,a3,a1,a6,a2]] else [[a5,a4,a3,a1,b0,a6,a2],[a5,d2,a3,a1,a6,a2,a8]]))) else (if b < 204 then (if b < 202 then (if b < 201 then [[g2,a5,a4,a3,a1,a6,a2],[d3,a5,a4,a3,b0,a6,a2]] else [[c7,a5,a4,a3,a1,a6,a2],[c1,a5,a4,a3,a1,a6,a2]]) else (if b < 203 then [[a5,a4,a3,a1,a6,a2,d4]] else [[a5,c9,a4,a3,a1,a6,b8]])) else (if b < 206 then (if b < 205 then [] else [[a5,a4,a3,a1,c3,a6,a2,c4],[a5,a4,a3,a1,a6,a2,h4]]) else (if b < 207 then [[d3,a5,c5,a3,a1,a6,a2]] else [[a5,a4,a3,b5,a1,a6,a2,b8]])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [[a5,c9,a4,a3,b0,a6,a2]] else []) else (if b < 211 then [[d7,a5,a4,a3,a1,a6,a2]] else [[a5,a4,a3,a1,a6,a2,d9]])) else (if b < 214 then (if b < 213 then [[a9,a5,c5,a4,a3,a1,a6,a2]] else []) else (if b < 215 then [[a5,a4,a3,a1,c3,a6,a2,d0]] else [[f9,a5,a4,a3,a1,a6,a2]]))) else (if b < 220 then (if b < 218 then (if b < 217 then [[a5,a4,a3,a1,d6,a2,d0]] else [[a5,b7,c5,a4,a3,a1,a6,a2]]) else (if b < 219 then [] else [[i7,a5,a4,a3,a1,a6,a2]])) else (if b < 222 then (if b < 221 then [] else [[c7,a5,a4,a3,a1,a6,a2,c4]]) else (if b < 223 then [[k3,a5,a4,a3,a1,a6,a2],[a5,b9,d2,a3,a1,a6,a2]] else [[a5,a4,d2,a3,a1,a6,a2,d0],[a5,d2,a3,a1,b4,a6,a2]]))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [[a5,a4,a3,a1,a6,a2,d0,b8],[a5,a4,a3,a1,c3,a6,b8]] else [[a5,a4,a3,a1,a6,a2,j0]]) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [[a5,a4,a3,a7,a1,a6,c2]] else [[d5,a5,a4,a3,a1,a6,d6,a2],[a5,a4,a3,b0,c3,a6,a2]]) else (if b < 231 then [[c7,a5,a4,a3,a1,a6,a2,d0],[c1,a5,a4,a3,a1,a6,a2,d0],[c1,a5,a4,a3,a1,c3,a6]] else [[a5,a4,a3,a1,a6,b6,b8],[a5,d2,a3,c6,a1,a6,a2]]))) else (if b < 236 then (if b < 234 then (if b < 233 then [[a5,a4,a3,a1,b2,a6,a2]] else [[a5,a4,d2,a3,a1,a6,b8]]) else (if b < 235 then [] else [])) else (if b < 238 then (if b < 237 then [[a5,a4,a3,a1,a6,d6,a2],[a5,a4,a3,b0,a6,b6,a2]] else [[a9,a5,d2,a3,a1,a6,a2],[b1,a5,a4,a3,a1,a6,a2]]) else (if b < 239 then [[a5,a4,d2,a3,b0,a6,a2],[a5,a4,a3,a1,b0,a6,b8]] else [[a5,a4,a3,b0,a6,a2,b8],[a5,a3,c6,a1,a6,a2,d4]])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [[h8,a5,a4,a3,a1,a6,a2],[e9,a5,a4,a3,a1,a6,a2],[c7,a5,a4,a3,a1,a6,b8],[c1,a5,a4,a3,a1,a6,b8]] else [[a5,a4,a3,a1,a6,d4,b8]]) else (if b < 243 then [[d5,b3,a5,a4,a3,a1,a6,a2],[a5,b7,d2,a3,a1,a6,a2]] else [])) else (if b < 246 then (if b < 245 then [[a5,c5,d2,a3,a1,a6,a2]] else [[d5,a5,a4,a3,a1,a6,a2],[c7,a5,a4,a3,b0,a6,a2],[c1,a5,a4,a3,b0,a6,a2]]) else (if b < 247 then [[a5,a4,a3,e5,a1,a6,a2],[a5,a4,a3,b0,a6,a2,d4]] else []))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else [[b3,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a7,a1,a6,a2]]) else (if b < 251 then [] else [[a5,a4,a3,a1,a6,c2,c4]])) else (if b < 254 then (if b < 253 then [[a5,a4,a3,k5,a1,a6,a2],[a5,a4,a3,a1,a6,a2]] else []) else (if b < 255 then [] else (if b < 256 then [] else [])))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def layer8 (b : Nat) : List (List W) :=
  (if b < 128 then (if b < 64 then (if b < 32 then (if b < 16 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then [] else []) else (if b < 3 then [] else [])) else (if b < 6 then (if b < 5 then [] else []) else (if b < 7 then [] else [[a5,a4,a3,b5,a1,a6,a2]]))) else (if b < 12 then (if b < 10 then (if b < 9 then [] else []) else (if b < 11 then [] else [])) else (if b < 14 then (if b < 13 then [] else []) else (if b < 15 then [] else [[a5,a4,a3,a1,a6,a2,c4]])))) else (if b < 24 then (if b < 20 then (if b < 18 then (if b < 17 then [] else []) else (if b < 19 then [] else [])) else (if b < 22 then (if b < 21 then [] else []) else (if b < 23 then [] else []))) else (if b < 28 then (if b < 26 then (if b < 25 then [[a5,a4,a3,a1,a6,a2,d0]] else []) else (if b < 27 then [] else [])) else (if b < 30 then (if b < 29 then [] else []) else (if b < 31 then [] else []))))) else (if b < 48 then (if b < 40 then (if b < 36 then (if b < 34 then (if b < 33 then [] else []) else (if b < 35 then [[a5,a4,a3,a1,a6,b8]] else [])) else (if b < 38 then (if b < 37 then [] else []) else (if b < 39 then [] else [[a5,a4,a3,b0,a6,a2]]))) else (if b < 44 then (if b < 42 then (if b < 41 then [] else []) else (if b < 43 then [] else [[d1,a5,a4,a3,a1,a6,a2]])) else (if b < 46 then (if b < 45 then [] else []) else (if b < 47 then [] else [])))) else (if b < 56 then (if b < 52 then (if b < 50 then (if b < 49 then [] else []) else (if b < 51 then [] else [])) else (if b < 54 then (if b < 53 then [] else []) else (if b < 55 then [] else []))) else (if b < 60 then (if b < 58 then (if b < 57 then [] else []) else (if b < 59 then [] else [])) else (if b < 62 then (if b < 61 then [] else []) else (if b < 63 then [[a5,a4,a3,a1,a6,a2,a8]] else [])))))) else (if b < 96 then (if b < 80 then (if b < 72 then (if b < 68 then (if b < 66 then (if b < 65 then [] else []) else (if b < 67 then [] else [])) else (if b < 70 then (if b < 69 then [] else []) else (if b < 71 then [] else []))) else (if b < 76 then (if b < 74 then (if b < 73 then [] else []) else (if b < 75 then [] else [])) else (if b < 78 then (if b < 77 then [] else []) else (if b < 79 then [] else [])))) else (if b < 88 then (if b < 84 then (if b < 82 then (if b < 81 then [] else []) else (if b < 83 then [] else [])) else (if b < 86 then (if b < 85 then [] else [[a5,b9,a4,a3,a1,a6,a2]]) else (if b < 87 then [[a5,a4,a3,a1,b4,a6,a2]] else []))) else (if b < 92 then (if b < 90 then (if b < 89 then [] else []) else (if b < 91 then [] else [])) else (if b < 94 then (if b < 93 then [] else []) else (if b < 95 then [[a5,a4,a3,c6,a1,a6,a2]] else []))))) else (if b < 112 then (if b < 104 then (if b < 100 then (if b < 98 then (if b < 97 then [] else []) else (if b < 99 then [] else [])) else (if b < 102 then (if b < 101 then [[a9,a5,a4,a3,a1,a6,a2]] else []) else (if b < 103 then [] else []))) else (if b < 108 then (if b < 106 then (if b < 105 then [] else [[a5,b7,a4,a3,a1,a6,a2]]) else (if b < 107 then [] else [[a5,c5,a4,a3,a1,a6,a2]])) else (if b < 110 then (if b < 109 then [] else []) else (if b < 111 then [] else [])))) else (if b < 120 then (if b < 116 then (if b < 114 then (if b < 113 then [] else []) else (if b < 115 then [] else [])) else (if b < 118 then (if b < 117 then [] else []) else (if b < 119 then [] else []))) else (if b < 124 then (if b < 122 then (if b < 121 then [] else []) else (if b < 123 then [] else [[a5,a4,a3,c8,a1,a6,a2]])) else (if b < 126 then (if b < 125 then [] else []) else (if b < 127 then [] else []))))))) else (if b < 192 then (if b < 160 then (if b < 144 then (if b < 136 then (if b < 132 then (if b < 130 then (if b < 129 then [[a5,a4,a3,a1,a6,a2,c0]] else []) else (if b < 131 then [] else [])) else (if b < 134 then (if b < 133 then [[a5,d2,a3,a1,a6,a2]] else []) else (if b < 135 then [] else [[a5,a4,a3,a1,a6,a2,c2]]))) else (if b < 140 then (if b < 138 then (if b < 137 then [] else []) else (if b < 139 then [] else [])) else (if b < 142 then (if b < 141 then [] else []) else (if b < 143 then [] else [])))) else (if b < 152 then (if b < 148 then (if b < 146 then (if b < 145 then [] else []) else (if b < 147 then [] else [])) else (if b < 150 then (if b < 149 then [] else []) else (if b < 151 then [] else []))) else (if b < 156 then (if b < 154 then (if b < 153 then [] else []) else (if b < 155 then [] else [])) else (if b < 158 then (if b < 157 then [[d3,a5,a4,a3,a1,a6,a2]] else []) else (if b < 159 then [] else []))))) else (if b < 176 then (if b < 168 then (if b < 164 then (if b < 162 then (if b < 161 then [] else []) else (if b < 163 then [] else [])) else (if b < 166 then (if b < 165 then [[a5,c9,a4,a3,a1,a6,a2]] else []) else (if b < 167 then [] else []))) else (if b < 172 then (if b < 170 then (if b < 169 then [] else []) else (if b < 171 then [] else [])) else (if b < 174 then (if b < 173 then [] else []) else (if b < 175 then [] else [])))) else (if b < 184 then (if b < 180 then (if b < 178 then (if b < 177 then [] else []) else (if b < 179 then [] else [])) else (if b < 182 then (if b < 181 then [] else []) else (if b < 183 then [] else []))) else (if b < 188 then (if b < 186 then (if b < 185 then [] else [[a5,a4,a3,a1,c3,a6,a2]]) else (if b < 187 then [] else [])) else (if b < 190 then (if b < 189 then [] else []) else (if b < 191 then [] else [])))))) else (if b < 224 then (if b < 208 then (if b < 200 then (if b < 196 then (if b < 194 then (if b < 193 then [[a5,a4,a3,a1,a6,b6,a2]] else []) else (if b < 195 then [[a5,a4,d2,a3,a1,a6,a2]] else [[a5,a4,a3,a1,a6,a2,b8]])) else (if b < 198 then (if b < 197 then [] else []) else (if b < 199 then [] else [[a5,a4,a3,a1,b0,a6,a2]]))) else (if b < 204 then (if b < 202 then (if b < 201 then [] else [[c7,a5,a4,a3,a1,a6,a2],[c1,a5,a4,a3,a1,a6,a2]]) else (if b < 203 then [[a5,a4,a3,a1,a6,a2,d4]] else [])) else (if b < 206 then (if b < 205 then [] else []) else (if b < 207 then [] else [])))) else (if b < 216 then (if b < 212 then (if b < 210 then (if b < 209 then [] else []) else (if b < 211 then [] else [])) else (if b < 214 then (if b < 213 then [] else []) else (if b < 215 then [] else []))) else (if b < 220 then (if b < 218 then (if b < 217 then [] else []) else (if b < 219 then [] else [])) else (if b < 222 then (if b < 221 then [] else []) else (if b < 223 then [] else []))))) else (if b < 240 then (if b < 232 then (if b < 228 then (if b < 226 then (if b < 225 then [] else []) else (if b < 227 then [] else [])) else (if b < 230 then (if b < 229 then [] else []) else (if b < 231 then [] else []))) else (if b < 236 then (if b < 234 then (if b < 233 then [[a5,a4,a3,a1,b2,a6,a2]] else []) else (if b < 235 then [] else [])) else (if b < 238 then (if b < 237 then [[a5,a4,a3,a1,a6,d6,a2]] else [[b1,a5,a4,a3,a1,a6,a2]]) else (if b < 239 then [] else [])))) else (if b < 248 then (if b < 244 then (if b < 242 then (if b < 241 then [] else []) else (if b < 243 then [] else [])) else (if b < 246 then (if b < 245 then [] else [[d5,a5,a4,a3,a1,a6,a2]]) else (if b < 247 then [] else []))) else (if b < 252 then (if b < 250 then (if b < 249 then [] else [[b3,a5,a4,a3,a1,a6,a2],[a5,a4,a3,a7,a1,a6,a2]]) else (if b < 251 then [] else [])) else (if b < 254 then (if b < 253 then [] else []) else (if b < 255 then [] else (if b < 256 then [] else [])))))))))
def table (k : Nat) (b : Fin 257) : List (List W) := if k=4 then layer4 b.val else if k=5 then layer5 b.val else if k=6 then layer6 b.val else if k=7 then layer7 b.val else if k=8 then layer8 b.val else []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_0 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_1 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_3 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*3) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_4 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*4) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_5 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*5) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_6 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*6) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_7 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*7) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_8 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_9 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*9) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_10 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*10) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_11 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*11) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_12 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*12) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_13 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*13) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_14 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*14) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_15 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*15) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_16 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*16) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_17 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*17) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_18 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*18) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_19 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*19) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_20 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*20) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_21 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_22 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*22) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_23 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*23) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_24 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_27 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*27) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_28 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*28) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_29 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*29) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_30 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*30) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_31 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*31) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_32 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*32) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_33 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*33) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_34 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_35 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*35) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_36 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*36) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_37 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*37) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_38 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*38) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_39 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*39) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_40 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*40) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_41 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*41) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_42 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*42) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_43 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*43) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_44 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*44) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_45 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*45) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_46 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*46) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_47 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*47) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_48 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*48) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_49 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*49) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_50 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*50) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_51 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*51) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_52 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*52) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_53 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*53) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_56 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*56) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_57 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*57) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_58 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*58) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_59 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*59) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_60 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*60) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_61 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*61) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_62 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_63 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*63) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_64 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*64) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_65 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*65) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_66 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*66) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_67 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*67) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_68 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*68) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_70 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*70) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_71 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*71) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_72 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*72) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_73 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*73) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_74 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*74) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_75 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*75) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_77 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*77) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_79 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*79) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_80 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*80) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_81 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*81) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_82 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*82) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_84 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*84) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_85 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*85) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_86 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_87 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*87) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_89 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*89) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_90 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*90) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_91 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*91) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_92 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*92) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_93 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*93) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_94 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_95 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*95) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_97 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*97) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_100 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_101 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*101) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_103 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*103) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_104 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*104) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_105 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*105) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_107 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*107) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_108 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*108) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_109 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*109) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_110 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*110) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_111 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_112 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*112) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_113 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_114 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*114) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_115 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*115) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_116 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*116) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_117 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*117) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_118 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*118) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_119 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*119) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_120 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*120) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_121 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*121) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_122 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*122) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_123 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*123) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_124 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*124) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_125 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*125) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_126 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_127 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*127) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_128 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*128) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_129 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*129) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_130 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*130) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_131 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*131) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_132 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*132) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_133 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*133) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_135 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*135) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_137 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*137) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_138 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_139 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*139) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_140 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*140) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_141 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*141) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_142 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*142) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_144 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_145 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*145) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_146 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*146) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_147 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*147) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_148 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_149 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*149) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_150 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*150) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_151 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*151) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_152 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*152) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_153 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*153) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_155 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*155) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_157 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*157) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_158 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*158) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_159 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*159) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_160 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*160) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_162 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*162) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_163 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*163) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_166 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*166) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_167 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*167) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_168 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*168) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_169 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*169) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_170 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*170) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_171 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*171) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_172 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*172) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_173 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*173) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_174 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*174) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_175 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*175) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_177 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*177) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_178 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*178) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_179 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_180 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*180) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_181 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*181) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_182 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*182) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_183 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*183) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_184 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*184) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_185 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_186 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_187 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*187) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_188 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*188) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_189 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*189) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_191 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*191) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_192 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*192) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_193 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*193) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_195 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_196 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*196) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_197 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*197) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_198 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*198) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_199 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*199) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_200 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*200) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_202 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_203 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*203) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_204 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*204) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_205 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*205) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_206 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*206) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_207 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*207) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_208 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*208) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_209 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*209) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_210 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*210) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_211 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*211) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_212 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*212) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_213 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*213) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_214 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*214) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_215 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*215) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_216 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*216) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_217 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*217) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_218 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*218) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_219 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_220 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*220) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_221 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*221) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_224 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*224) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_225 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*225) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_226 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*226) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_228 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*228) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_229 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*229) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_230 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*230) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_232 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*232) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_233 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*233) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_234 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*234) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_235 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*235) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_236 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*236) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_237 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*237) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_239 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*239) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_240 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*240) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_241 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*241) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_242 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*242) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_243 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*243) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_244 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*244) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_245 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*245) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_246 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*246) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_247 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*247) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_248 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*248) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_249 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*249) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_250 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*250) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_251 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*251) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_252 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*252) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_253 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*253) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked4_256 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*256) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_0 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_1 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_2 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*2) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_3 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*3) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_5 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*5) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_6 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*6) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_9 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*9) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_10 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*10) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_11 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*11) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_12 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*12) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_13 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*13) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_17 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*17) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_18 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*18) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_21 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_22 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*22) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_27 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*27) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_29 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*29) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_30 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*30) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_33 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*33) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_34 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_36 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*36) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_38 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*38) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_39 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*39) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_41 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*41) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_42 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*42) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_43 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*43) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_44 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*44) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_45 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*45) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_50 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*50) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_51 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*51) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_54 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*54) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_56 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*56) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_57 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*57) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_58 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*58) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_60 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*60) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_63 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*63) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_65 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*65) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_66 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*66) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_68 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*68) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_71 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*71) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_72 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*72) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_73 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*73) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_75 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*75) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_77 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*77) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_78 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*78) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_80 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*80) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_81 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*81) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_86 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_87 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*87) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_93 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*93) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_94 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_97 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*97) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_98 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*98) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_99 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*99) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_100 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_106 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*106) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_107 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*107) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_108 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*108) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_109 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*109) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_110 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*110) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_111 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_113 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_114 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*114) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_115 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*115) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_116 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*116) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_117 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*117) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_118 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*118) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_119 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*119) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_121 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*121) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_122 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*122) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_123 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*123) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_124 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*124) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_125 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*125) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_126 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_127 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*127) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_128 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*128) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_131 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*131) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_132 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*132) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_133 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*133) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_134 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*134) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_136 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*136) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_137 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*137) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_138 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_142 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*142) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_143 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*143) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_144 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_145 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*145) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_146 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*146) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_147 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*147) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_148 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_150 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*150) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_153 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*153) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_156 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*156) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_158 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*158) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_159 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*159) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_161 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*161) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_162 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*162) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_163 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*163) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_164 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*164) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_166 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*166) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_170 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*170) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_171 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*171) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_174 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*174) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_176 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*176) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_177 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*177) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_178 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*178) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_179 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_180 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*180) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_181 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*181) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_182 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*182) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_186 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_187 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*187) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_191 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*191) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_192 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*192) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_193 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*193) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_195 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_197 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*197) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_198 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*198) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_200 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*200) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_201 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*201) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_202 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_203 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*203) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_204 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*204) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_207 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*207) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_208 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*208) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_212 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*212) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_214 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*214) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_215 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*215) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_216 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*216) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_218 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*218) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_219 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_220 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*220) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_222 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*222) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_223 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*223) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_227 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*227) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_229 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*229) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_230 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*230) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_231 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*231) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_232 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*232) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_233 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*233) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_234 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*234) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_236 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*236) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_237 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*237) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_238 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*238) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_239 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*239) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_240 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*240) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_241 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*241) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_242 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*242) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_244 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*244) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_245 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*245) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_246 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*246) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_247 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*247) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_248 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*248) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_249 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*249) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_250 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*250) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_251 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*251) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_252 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*252) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_254 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*254) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked5_256 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*256) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_0 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_1 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*1) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_3 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*3) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_4 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*4) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_6 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*6) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_7 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*7) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_10 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*10) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_11 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*11) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_14 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*14) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_15 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*15) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_17 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*17) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_21 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_23 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*23) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_24 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_26 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*26) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_27 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*27) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_30 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*30) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_32 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*32) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_33 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*33) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_34 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_39 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*39) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_42 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*42) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_43 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*43) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_44 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*44) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_54 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*54) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_56 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*56) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_57 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*57) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_59 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*59) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_62 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_64 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*64) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_67 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*67) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_68 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*68) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_69 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*69) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_70 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*70) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_76 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*76) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_78 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*78) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_81 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*81) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_82 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*82) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_85 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*85) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_86 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_88 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*88) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_93 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*93) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_94 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_99 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*99) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_100 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_105 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*105) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_107 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*107) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_108 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*108) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_109 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*109) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_111 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_113 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_118 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*118) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_123 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*123) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_124 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*124) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_125 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*125) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_126 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_128 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*128) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_130 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*130) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_132 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*132) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_135 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*135) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_137 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*137) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_138 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_140 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*140) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_144 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_145 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*145) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_146 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*146) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_148 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_150 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*150) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_151 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*151) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_152 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*152) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_154 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*154) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_155 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*155) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_156 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*156) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_157 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*157) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_160 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*160) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_163 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*163) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_164 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*164) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_169 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*169) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_170 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*170) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_172 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*172) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_176 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*176) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_178 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*178) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_180 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*180) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_182 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*182) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_184 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*184) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_185 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_186 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_190 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*190) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_192 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*192) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_194 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*194) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_195 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_196 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*196) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_197 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*197) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_198 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*198) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_199 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*199) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_200 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*200) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_201 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*201) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_202 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_203 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*203) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_205 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*205) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_208 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*208) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_209 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*209) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_210 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*210) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_211 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*211) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_215 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*215) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_217 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*217) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_218 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*218) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_219 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_220 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*220) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_222 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*222) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_223 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*223) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_224 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*224) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_225 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*225) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_230 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*230) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_231 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*231) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_232 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*232) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_234 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*234) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_236 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*236) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_237 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*237) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_238 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*238) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_240 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*240) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_244 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*244) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_245 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*245) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_246 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*246) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_248 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*248) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_249 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*249) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_250 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*250) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_251 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*251) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_252 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*252) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_254 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*254) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_255 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*255) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked6_256 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*256) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*0) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_3 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*3) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_4 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*4) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_7 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*7) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_8 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_9 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*9) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_10 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*10) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_11 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*11) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_12 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*12) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_14 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*14) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_15 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*15) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_16 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*16) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_17 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*17) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_18 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*18) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_19 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*19) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_21 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*21) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_23 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*23) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_24 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_27 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*27) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_30 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*30) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_31 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*31) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_32 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*32) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_34 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_35 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*35) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_36 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*36) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_38 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*38) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_39 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*39) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_40 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*40) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_42 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*42) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_43 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*43) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_44 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*44) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_46 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*46) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_47 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*47) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_49 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*49) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_50 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*50) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_51 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*51) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_54 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*54) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_56 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*56) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_59 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*59) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_62 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_63 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*63) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_65 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*65) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_67 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*67) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_68 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*68) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_72 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*72) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_74 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*74) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_75 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*75) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_77 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*77) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_78 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*78) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_79 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*79) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_81 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*81) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_82 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*82) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_85 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*85) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_86 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_87 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*87) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_91 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*91) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_94 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_97 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*97) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_99 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*99) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_100 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_101 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*101) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_104 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*104) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_105 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*105) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_106 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*106) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_107 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*107) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_111 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*111) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_112 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*112) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_113 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*113) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_116 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*116) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_117 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*117) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_118 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*118) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_121 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*121) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_123 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*123) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_124 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*124) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_125 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*125) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_126 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*126) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_127 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*127) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_128 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*128) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_129 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*129) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_130 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*130) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_132 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*132) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_133 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*133) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_134 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*134) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_135 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*135) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_136 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*136) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_137 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*137) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_138 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*138) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_139 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*139) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_141 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*141) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_143 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*143) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_144 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*144) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_145 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*145) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_146 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*146) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_148 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*148) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_149 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*149) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_150 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*150) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_151 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*151) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_152 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*152) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_156 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*156) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_157 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*157) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_160 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*160) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_161 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*161) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_162 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*162) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_163 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*163) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_164 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*164) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_167 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*167) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_169 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*169) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_171 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*171) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_172 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*172) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_174 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*174) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_176 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*176) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_178 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*178) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_179 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*179) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_180 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*180) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_182 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*182) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_185 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_186 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*186) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_187 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*187) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_190 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*190) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_191 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*191) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_192 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*192) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_193 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*193) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_194 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*194) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_195 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_197 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*197) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_198 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*198) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_199 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*199) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_200 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*200) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_201 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*201) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_202 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_203 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*203) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_205 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*205) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_206 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*206) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_207 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*207) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_208 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*208) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_210 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*210) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_211 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*211) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_212 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*212) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_214 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*214) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_215 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*215) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_216 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*216) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_217 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*217) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_219 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*219) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_221 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*221) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_222 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*222) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_223 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*223) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_224 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*224) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_225 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*225) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_228 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*228) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_229 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*229) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_230 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*230) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_231 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*231) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_232 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*232) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_233 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*233) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_236 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*236) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_237 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*237) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_238 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*238) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_239 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*239) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_240 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*240) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_241 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*241) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_242 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*242) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_244 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*244) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_245 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*245) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_246 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*246) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_249 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*249) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_251 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*251) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked7_252 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*252) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_7 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*7) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_15 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*15) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_24 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*24) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_34 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*34) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_39 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*39) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_43 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*43) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_62 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*62) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_85 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*85) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_86 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*86) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_94 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*94) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_100 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*100) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_105 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*105) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_107 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*107) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_123 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*123) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_128 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*128) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_132 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*132) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_135 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*135) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_156 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*156) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_164 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*164) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_185 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*185) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_192 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*192) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_194 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*194) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_195 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*195) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_199 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*199) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_201 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*201) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_202 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*202) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_232 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*232) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_236 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*236) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_237 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*237) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_245 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*245) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked8_249 : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*249) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem valid : PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.Valid table := by
  intro k b ws mem
  by_cases eq4 : k=4
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 4 (1*q.val) = true := by
      intro q
      fin_cases q
      · exact checked4_0
      · exact checked4_1
      · rfl
      · exact checked4_3
      · exact checked4_4
      · exact checked4_5
      · exact checked4_6
      · exact checked4_7
      · exact checked4_8
      · exact checked4_9
      · exact checked4_10
      · exact checked4_11
      · exact checked4_12
      · exact checked4_13
      · exact checked4_14
      · exact checked4_15
      · exact checked4_16
      · exact checked4_17
      · exact checked4_18
      · exact checked4_19
      · exact checked4_20
      · exact checked4_21
      · exact checked4_22
      · exact checked4_23
      · exact checked4_24
      · rfl
      · rfl
      · exact checked4_27
      · exact checked4_28
      · exact checked4_29
      · exact checked4_30
      · exact checked4_31
      · exact checked4_32
      · exact checked4_33
      · exact checked4_34
      · exact checked4_35
      · exact checked4_36
      · exact checked4_37
      · exact checked4_38
      · exact checked4_39
      · exact checked4_40
      · exact checked4_41
      · exact checked4_42
      · exact checked4_43
      · exact checked4_44
      · exact checked4_45
      · exact checked4_46
      · exact checked4_47
      · exact checked4_48
      · exact checked4_49
      · exact checked4_50
      · exact checked4_51
      · exact checked4_52
      · exact checked4_53
      · rfl
      · rfl
      · exact checked4_56
      · exact checked4_57
      · exact checked4_58
      · exact checked4_59
      · exact checked4_60
      · exact checked4_61
      · exact checked4_62
      · exact checked4_63
      · exact checked4_64
      · exact checked4_65
      · exact checked4_66
      · exact checked4_67
      · exact checked4_68
      · rfl
      · exact checked4_70
      · exact checked4_71
      · exact checked4_72
      · exact checked4_73
      · exact checked4_74
      · exact checked4_75
      · rfl
      · exact checked4_77
      · rfl
      · exact checked4_79
      · exact checked4_80
      · exact checked4_81
      · exact checked4_82
      · rfl
      · exact checked4_84
      · exact checked4_85
      · exact checked4_86
      · exact checked4_87
      · rfl
      · exact checked4_89
      · exact checked4_90
      · exact checked4_91
      · exact checked4_92
      · exact checked4_93
      · exact checked4_94
      · exact checked4_95
      · rfl
      · exact checked4_97
      · rfl
      · rfl
      · exact checked4_100
      · exact checked4_101
      · rfl
      · exact checked4_103
      · exact checked4_104
      · exact checked4_105
      · rfl
      · exact checked4_107
      · exact checked4_108
      · exact checked4_109
      · exact checked4_110
      · exact checked4_111
      · exact checked4_112
      · exact checked4_113
      · exact checked4_114
      · exact checked4_115
      · exact checked4_116
      · exact checked4_117
      · exact checked4_118
      · exact checked4_119
      · exact checked4_120
      · exact checked4_121
      · exact checked4_122
      · exact checked4_123
      · exact checked4_124
      · exact checked4_125
      · exact checked4_126
      · exact checked4_127
      · exact checked4_128
      · exact checked4_129
      · exact checked4_130
      · exact checked4_131
      · exact checked4_132
      · exact checked4_133
      · rfl
      · exact checked4_135
      · rfl
      · exact checked4_137
      · exact checked4_138
      · exact checked4_139
      · exact checked4_140
      · exact checked4_141
      · exact checked4_142
      · rfl
      · exact checked4_144
      · exact checked4_145
      · exact checked4_146
      · exact checked4_147
      · exact checked4_148
      · exact checked4_149
      · exact checked4_150
      · exact checked4_151
      · exact checked4_152
      · exact checked4_153
      · rfl
      · exact checked4_155
      · rfl
      · exact checked4_157
      · exact checked4_158
      · exact checked4_159
      · exact checked4_160
      · rfl
      · exact checked4_162
      · exact checked4_163
      · rfl
      · rfl
      · exact checked4_166
      · exact checked4_167
      · exact checked4_168
      · exact checked4_169
      · exact checked4_170
      · exact checked4_171
      · exact checked4_172
      · exact checked4_173
      · exact checked4_174
      · exact checked4_175
      · rfl
      · exact checked4_177
      · exact checked4_178
      · exact checked4_179
      · exact checked4_180
      · exact checked4_181
      · exact checked4_182
      · exact checked4_183
      · exact checked4_184
      · exact checked4_185
      · exact checked4_186
      · exact checked4_187
      · exact checked4_188
      · exact checked4_189
      · rfl
      · exact checked4_191
      · exact checked4_192
      · exact checked4_193
      · rfl
      · exact checked4_195
      · exact checked4_196
      · exact checked4_197
      · exact checked4_198
      · exact checked4_199
      · exact checked4_200
      · rfl
      · exact checked4_202
      · exact checked4_203
      · exact checked4_204
      · exact checked4_205
      · exact checked4_206
      · exact checked4_207
      · exact checked4_208
      · exact checked4_209
      · exact checked4_210
      · exact checked4_211
      · exact checked4_212
      · exact checked4_213
      · exact checked4_214
      · exact checked4_215
      · exact checked4_216
      · exact checked4_217
      · exact checked4_218
      · exact checked4_219
      · exact checked4_220
      · exact checked4_221
      · rfl
      · rfl
      · exact checked4_224
      · exact checked4_225
      · exact checked4_226
      · rfl
      · exact checked4_228
      · exact checked4_229
      · exact checked4_230
      · rfl
      · exact checked4_232
      · exact checked4_233
      · exact checked4_234
      · exact checked4_235
      · exact checked4_236
      · exact checked4_237
      · rfl
      · exact checked4_239
      · exact checked4_240
      · exact checked4_241
      · exact checked4_242
      · exact checked4_243
      · exact checked4_244
      · exact checked4_245
      · exact checked4_246
      · exact checked4_247
      · exact checked4_248
      · exact checked4_249
      · exact checked4_250
      · exact checked4_251
      · exact checked4_252
      · exact checked4_253
      · rfl
      · rfl
      · exact checked4_256
    exact PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.block_sound table 4 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq5 : k=5
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 5 (1*q.val) = true := by
      intro q
      fin_cases q
      · exact checked5_0
      · exact checked5_1
      · exact checked5_2
      · exact checked5_3
      · rfl
      · exact checked5_5
      · exact checked5_6
      · rfl
      · rfl
      · exact checked5_9
      · exact checked5_10
      · exact checked5_11
      · exact checked5_12
      · exact checked5_13
      · rfl
      · rfl
      · rfl
      · exact checked5_17
      · exact checked5_18
      · rfl
      · rfl
      · exact checked5_21
      · exact checked5_22
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_27
      · rfl
      · exact checked5_29
      · exact checked5_30
      · rfl
      · rfl
      · exact checked5_33
      · exact checked5_34
      · rfl
      · exact checked5_36
      · rfl
      · exact checked5_38
      · exact checked5_39
      · rfl
      · exact checked5_41
      · exact checked5_42
      · exact checked5_43
      · exact checked5_44
      · exact checked5_45
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_50
      · exact checked5_51
      · rfl
      · rfl
      · exact checked5_54
      · rfl
      · exact checked5_56
      · exact checked5_57
      · exact checked5_58
      · rfl
      · exact checked5_60
      · rfl
      · rfl
      · exact checked5_63
      · rfl
      · exact checked5_65
      · exact checked5_66
      · rfl
      · exact checked5_68
      · rfl
      · rfl
      · exact checked5_71
      · exact checked5_72
      · exact checked5_73
      · rfl
      · exact checked5_75
      · rfl
      · exact checked5_77
      · exact checked5_78
      · rfl
      · exact checked5_80
      · exact checked5_81
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_86
      · exact checked5_87
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_93
      · exact checked5_94
      · rfl
      · rfl
      · exact checked5_97
      · exact checked5_98
      · exact checked5_99
      · exact checked5_100
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked5_106
      · exact checked5_107
      · exact checked5_108
      · exact checked5_109
      · exact checked5_110
      · exact checked5_111
      · rfl
      · exact checked5_113
      · exact checked5_114
      · exact checked5_115
      · exact checked5_116
      · exact checked5_117
      · exact checked5_118
      · exact checked5_119
      · rfl
      · exact checked5_121
      · exact checked5_122
      · exact checked5_123
      · exact checked5_124
      · exact checked5_125
      · exact checked5_126
      · exact checked5_127
      · exact checked5_128
      · rfl
      · rfl
      · exact checked5_131
      · exact checked5_132
      · exact checked5_133
      · exact checked5_134
      · rfl
      · exact checked5_136
      · exact checked5_137
      · exact checked5_138
      · rfl
      · rfl
      · rfl
      · exact checked5_142
      · exact checked5_143
      · exact checked5_144
      · exact checked5_145
      · exact checked5_146
      · exact checked5_147
      · exact checked5_148
      · rfl
      · exact checked5_150
      · rfl
      · rfl
      · exact checked5_153
      · rfl
      · rfl
      · exact checked5_156
      · rfl
      · exact checked5_158
      · exact checked5_159
      · rfl
      · exact checked5_161
      · exact checked5_162
      · exact checked5_163
      · exact checked5_164
      · rfl
      · exact checked5_166
      · rfl
      · rfl
      · rfl
      · exact checked5_170
      · exact checked5_171
      · rfl
      · rfl
      · exact checked5_174
      · rfl
      · exact checked5_176
      · exact checked5_177
      · exact checked5_178
      · exact checked5_179
      · exact checked5_180
      · exact checked5_181
      · exact checked5_182
      · rfl
      · rfl
      · rfl
      · exact checked5_186
      · exact checked5_187
      · rfl
      · rfl
      · rfl
      · exact checked5_191
      · exact checked5_192
      · exact checked5_193
      · rfl
      · exact checked5_195
      · rfl
      · exact checked5_197
      · exact checked5_198
      · rfl
      · exact checked5_200
      · exact checked5_201
      · exact checked5_202
      · exact checked5_203
      · exact checked5_204
      · rfl
      · rfl
      · exact checked5_207
      · exact checked5_208
      · rfl
      · rfl
      · rfl
      · exact checked5_212
      · rfl
      · exact checked5_214
      · exact checked5_215
      · exact checked5_216
      · rfl
      · exact checked5_218
      · exact checked5_219
      · exact checked5_220
      · rfl
      · exact checked5_222
      · exact checked5_223
      · rfl
      · rfl
      · rfl
      · exact checked5_227
      · rfl
      · exact checked5_229
      · exact checked5_230
      · exact checked5_231
      · exact checked5_232
      · exact checked5_233
      · exact checked5_234
      · rfl
      · exact checked5_236
      · exact checked5_237
      · exact checked5_238
      · exact checked5_239
      · exact checked5_240
      · exact checked5_241
      · exact checked5_242
      · rfl
      · exact checked5_244
      · exact checked5_245
      · exact checked5_246
      · exact checked5_247
      · exact checked5_248
      · exact checked5_249
      · exact checked5_250
      · exact checked5_251
      · exact checked5_252
      · rfl
      · exact checked5_254
      · rfl
      · exact checked5_256
    exact PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.block_sound table 5 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq6 : k=6
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 6 (1*q.val) = true := by
      intro q
      fin_cases q
      · exact checked6_0
      · exact checked6_1
      · rfl
      · exact checked6_3
      · exact checked6_4
      · rfl
      · exact checked6_6
      · exact checked6_7
      · rfl
      · rfl
      · exact checked6_10
      · exact checked6_11
      · rfl
      · rfl
      · exact checked6_14
      · exact checked6_15
      · rfl
      · exact checked6_17
      · rfl
      · rfl
      · rfl
      · exact checked6_21
      · rfl
      · exact checked6_23
      · exact checked6_24
      · rfl
      · exact checked6_26
      · exact checked6_27
      · rfl
      · rfl
      · exact checked6_30
      · rfl
      · exact checked6_32
      · exact checked6_33
      · exact checked6_34
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_39
      · rfl
      · rfl
      · exact checked6_42
      · exact checked6_43
      · exact checked6_44
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_54
      · rfl
      · exact checked6_56
      · exact checked6_57
      · rfl
      · exact checked6_59
      · rfl
      · rfl
      · exact checked6_62
      · rfl
      · exact checked6_64
      · rfl
      · rfl
      · exact checked6_67
      · exact checked6_68
      · exact checked6_69
      · exact checked6_70
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_76
      · rfl
      · exact checked6_78
      · rfl
      · rfl
      · exact checked6_81
      · exact checked6_82
      · rfl
      · rfl
      · exact checked6_85
      · exact checked6_86
      · rfl
      · exact checked6_88
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_93
      · exact checked6_94
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_99
      · exact checked6_100
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_105
      · rfl
      · exact checked6_107
      · exact checked6_108
      · exact checked6_109
      · rfl
      · exact checked6_111
      · rfl
      · exact checked6_113
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_118
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_123
      · exact checked6_124
      · exact checked6_125
      · exact checked6_126
      · rfl
      · exact checked6_128
      · rfl
      · exact checked6_130
      · rfl
      · exact checked6_132
      · rfl
      · rfl
      · exact checked6_135
      · rfl
      · exact checked6_137
      · exact checked6_138
      · rfl
      · exact checked6_140
      · rfl
      · rfl
      · rfl
      · exact checked6_144
      · exact checked6_145
      · exact checked6_146
      · rfl
      · exact checked6_148
      · rfl
      · exact checked6_150
      · exact checked6_151
      · exact checked6_152
      · rfl
      · exact checked6_154
      · exact checked6_155
      · exact checked6_156
      · exact checked6_157
      · rfl
      · rfl
      · exact checked6_160
      · rfl
      · rfl
      · exact checked6_163
      · exact checked6_164
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_169
      · exact checked6_170
      · rfl
      · exact checked6_172
      · rfl
      · rfl
      · rfl
      · exact checked6_176
      · rfl
      · exact checked6_178
      · rfl
      · exact checked6_180
      · rfl
      · exact checked6_182
      · rfl
      · exact checked6_184
      · exact checked6_185
      · exact checked6_186
      · rfl
      · rfl
      · rfl
      · exact checked6_190
      · rfl
      · exact checked6_192
      · rfl
      · exact checked6_194
      · exact checked6_195
      · exact checked6_196
      · exact checked6_197
      · exact checked6_198
      · exact checked6_199
      · exact checked6_200
      · exact checked6_201
      · exact checked6_202
      · exact checked6_203
      · rfl
      · exact checked6_205
      · rfl
      · rfl
      · exact checked6_208
      · exact checked6_209
      · exact checked6_210
      · exact checked6_211
      · rfl
      · rfl
      · rfl
      · exact checked6_215
      · rfl
      · exact checked6_217
      · exact checked6_218
      · exact checked6_219
      · exact checked6_220
      · rfl
      · exact checked6_222
      · exact checked6_223
      · exact checked6_224
      · exact checked6_225
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked6_230
      · exact checked6_231
      · exact checked6_232
      · rfl
      · exact checked6_234
      · rfl
      · exact checked6_236
      · exact checked6_237
      · exact checked6_238
      · rfl
      · exact checked6_240
      · rfl
      · rfl
      · rfl
      · exact checked6_244
      · exact checked6_245
      · exact checked6_246
      · rfl
      · exact checked6_248
      · exact checked6_249
      · exact checked6_250
      · exact checked6_251
      · exact checked6_252
      · rfl
      · exact checked6_254
      · exact checked6_255
      · exact checked6_256
    exact PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.block_sound table 6 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq7 : k=7
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 7 (1*q.val) = true := by
      intro q
      fin_cases q
      · exact checked7_0
      · rfl
      · rfl
      · exact checked7_3
      · exact checked7_4
      · rfl
      · rfl
      · exact checked7_7
      · exact checked7_8
      · exact checked7_9
      · exact checked7_10
      · exact checked7_11
      · exact checked7_12
      · rfl
      · exact checked7_14
      · exact checked7_15
      · exact checked7_16
      · exact checked7_17
      · exact checked7_18
      · exact checked7_19
      · rfl
      · exact checked7_21
      · rfl
      · exact checked7_23
      · exact checked7_24
      · rfl
      · rfl
      · exact checked7_27
      · rfl
      · rfl
      · exact checked7_30
      · exact checked7_31
      · exact checked7_32
      · rfl
      · exact checked7_34
      · exact checked7_35
      · exact checked7_36
      · rfl
      · exact checked7_38
      · exact checked7_39
      · exact checked7_40
      · rfl
      · exact checked7_42
      · exact checked7_43
      · exact checked7_44
      · rfl
      · exact checked7_46
      · exact checked7_47
      · rfl
      · exact checked7_49
      · exact checked7_50
      · exact checked7_51
      · rfl
      · rfl
      · exact checked7_54
      · rfl
      · exact checked7_56
      · rfl
      · rfl
      · exact checked7_59
      · rfl
      · rfl
      · exact checked7_62
      · exact checked7_63
      · rfl
      · exact checked7_65
      · rfl
      · exact checked7_67
      · exact checked7_68
      · rfl
      · rfl
      · rfl
      · exact checked7_72
      · rfl
      · exact checked7_74
      · exact checked7_75
      · rfl
      · exact checked7_77
      · exact checked7_78
      · exact checked7_79
      · rfl
      · exact checked7_81
      · exact checked7_82
      · rfl
      · rfl
      · exact checked7_85
      · exact checked7_86
      · exact checked7_87
      · rfl
      · rfl
      · rfl
      · exact checked7_91
      · rfl
      · rfl
      · exact checked7_94
      · rfl
      · rfl
      · exact checked7_97
      · rfl
      · exact checked7_99
      · exact checked7_100
      · exact checked7_101
      · rfl
      · rfl
      · exact checked7_104
      · exact checked7_105
      · exact checked7_106
      · exact checked7_107
      · rfl
      · rfl
      · rfl
      · exact checked7_111
      · exact checked7_112
      · exact checked7_113
      · rfl
      · rfl
      · exact checked7_116
      · exact checked7_117
      · exact checked7_118
      · rfl
      · rfl
      · exact checked7_121
      · rfl
      · exact checked7_123
      · exact checked7_124
      · exact checked7_125
      · exact checked7_126
      · exact checked7_127
      · exact checked7_128
      · exact checked7_129
      · exact checked7_130
      · rfl
      · exact checked7_132
      · exact checked7_133
      · exact checked7_134
      · exact checked7_135
      · exact checked7_136
      · exact checked7_137
      · exact checked7_138
      · exact checked7_139
      · rfl
      · exact checked7_141
      · rfl
      · exact checked7_143
      · exact checked7_144
      · exact checked7_145
      · exact checked7_146
      · rfl
      · exact checked7_148
      · exact checked7_149
      · exact checked7_150
      · exact checked7_151
      · exact checked7_152
      · rfl
      · rfl
      · rfl
      · exact checked7_156
      · exact checked7_157
      · rfl
      · rfl
      · exact checked7_160
      · exact checked7_161
      · exact checked7_162
      · exact checked7_163
      · exact checked7_164
      · rfl
      · rfl
      · exact checked7_167
      · rfl
      · exact checked7_169
      · rfl
      · exact checked7_171
      · exact checked7_172
      · rfl
      · exact checked7_174
      · rfl
      · exact checked7_176
      · rfl
      · exact checked7_178
      · exact checked7_179
      · exact checked7_180
      · rfl
      · exact checked7_182
      · rfl
      · rfl
      · exact checked7_185
      · exact checked7_186
      · exact checked7_187
      · rfl
      · rfl
      · exact checked7_190
      · exact checked7_191
      · exact checked7_192
      · exact checked7_193
      · exact checked7_194
      · exact checked7_195
      · rfl
      · exact checked7_197
      · exact checked7_198
      · exact checked7_199
      · exact checked7_200
      · exact checked7_201
      · exact checked7_202
      · exact checked7_203
      · rfl
      · exact checked7_205
      · exact checked7_206
      · exact checked7_207
      · exact checked7_208
      · rfl
      · exact checked7_210
      · exact checked7_211
      · exact checked7_212
      · rfl
      · exact checked7_214
      · exact checked7_215
      · exact checked7_216
      · exact checked7_217
      · rfl
      · exact checked7_219
      · rfl
      · exact checked7_221
      · exact checked7_222
      · exact checked7_223
      · exact checked7_224
      · exact checked7_225
      · rfl
      · rfl
      · exact checked7_228
      · exact checked7_229
      · exact checked7_230
      · exact checked7_231
      · exact checked7_232
      · exact checked7_233
      · rfl
      · rfl
      · exact checked7_236
      · exact checked7_237
      · exact checked7_238
      · exact checked7_239
      · exact checked7_240
      · exact checked7_241
      · exact checked7_242
      · rfl
      · exact checked7_244
      · exact checked7_245
      · exact checked7_246
      · rfl
      · rfl
      · exact checked7_249
      · rfl
      · exact checked7_251
      · exact checked7_252
      · rfl
      · rfl
      · rfl
      · rfl
    exact PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.block_sound table 7 b ws (by simpa only [Nat.div_one] using blocks b) mem
  by_cases eq8 : k=8
  · subst k
    have blocks : ∀ q : Fin 257, PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.blockValid table 8 (1*q.val) = true := by
      intro q
      fin_cases q
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_7
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_15
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_24
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_34
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_39
      · rfl
      · rfl
      · rfl
      · exact checked8_43
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_62
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_85
      · exact checked8_86
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_94
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_100
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_105
      · rfl
      · exact checked8_107
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_123
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_128
      · rfl
      · rfl
      · rfl
      · exact checked8_132
      · rfl
      · rfl
      · exact checked8_135
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_156
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_164
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_185
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_192
      · rfl
      · exact checked8_194
      · exact checked8_195
      · rfl
      · rfl
      · rfl
      · exact checked8_199
      · rfl
      · exact checked8_201
      · exact checked8_202
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_232
      · rfl
      · rfl
      · rfl
      · exact checked8_236
      · exact checked8_237
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact checked8_245
      · rfl
      · rfl
      · rfl
      · exact checked8_249
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    exact PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.block_sound table 8 b ws (by simpa only [Nat.div_one] using blocks b) mem
  simp [table,eq4,eq5,eq6,eq7,eq8] at mem
def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 10) && (cuts ws == -1) && PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.run table 9 (10-ws.length) ws
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 9 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 9 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have yes := PEqualNP.Outside.V_meta_111951__k11_aux.PSearch.complete table valid hg 9 ws (10-ws.length) hnd (by omega) hl'
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),by
    simp [sz,cuts_full hg hl',yes]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by decide +kernel
namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18446742961195118592 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positive_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g) (hn : ∀ g ∈ gs, g.op ≠ .not)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    9 < gs.length := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  have run := compile_pos gs o hg hn adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps goal a samples.toFinset) :
      build basicOps goal b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete (Or.inl rfl) samples (by decide +kernel) (lift low run)))

end PEqualNP.Outside.V_meta_111951__k11_aux.PositiveFloor

namespace PEqualNP.Outside.V_meta_111951__k11_aux.Cofactor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 6 → Bool) : Bool := PEqualNP.Outside.V_meta_111951__k11_aux.Free.f x
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 10 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := PEqualNP.Outside.V_meta_111951__k11_aux.Free.binary_lower C.gates C.output fan computes
  change C.gates.length ≤ s at size
  have le : PEqualNP.Outside.V_meta_111951__k11_aux.Floor.binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  by_contra! small
  have eq : PEqualNP.Outside.V_meta_111951__k11_aux.Floor.binaryCost C.gates = C.gates.length := by omega
  have allBin : ∀ g ∈ C.gates, PEqualNP.Outside.V_meta_111951__k11_aux.Floor.isBinary g = true := List.length_filter_eq_length_iff.mp eq
  have noNot : ∀ g ∈ C.gates, g.op ≠ .not := by
    intro g hg same
    have bin := allBin g hg
    simp [PEqualNP.Outside.V_meta_111951__k11_aux.Floor.isBinary,same] at bin
  have positive := PEqualNP.Outside.V_meta_111951__k11_aux.PositiveFloor.positive_lower C.gates C.output fan noNot computes
  omega
end PEqualNP.Outside.V_meta_111951__k11_aux.Cofactor

namespace PEqualNP.Outside.V_meta_111951__k11_aux.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 7 → Bool) : Bool := (18446744073709486076 * 2 ^ 64 + 18444773718806757376 : Nat).testBit (tableIndex x)
def c : Circuit := ⟨[
  ⟨.or, [2, 3]⟩,
  ⟨.and, [1, 5]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.and, [0, 10]⟩,
  ⟨.or, [7, 5]⟩,
  ⟨.or, [1, 12]⟩,
  ⟨.or, [7, 11]⟩,
  ⟨.and, [6, 13]⟩,
  ⟨.and, [9, 14]⟩,
  ⟨.or, [15, 16]⟩], 17⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computes : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) = f x := by decide +kernel
theorem upper : HasCircuitSize 7 f 11 := by
  refine ⟨c,?_,by decide +kernel,computes⟩
  simp [c,FanInTwo]
end PEqualNP.Outside.V_meta_111951__k11_aux.Upper

namespace PEqualNP.Outside.V_meta_111951__k11_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end Transfer
end PEqualNP.Outside.V_meta_111951__k11_aux

namespace PEqualNP.Outside.V_meta_111951__k11_aux.Lower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (x : Fin 7 → Bool) : Bool := (18446744073709486076 * 2 ^ 64 + 18444773718806757376 : Nat).testBit (tableIndex x)
def project : Fin 7 → Fin 6 := ![0,1,0,2,3,4,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 7 f7 s) : 11 ≤ s := by
  obtain ⟨s1,save,step⟩ := PEqualNP.Outside.V_meta_111951__k11_aux.Transfer.one_gate_at 6 f7 2 false s
    (by refine ⟨![false,false,false,false,true,false,false],?_⟩; decide +kernel)
    (by refine ⟨(fun _ => false),(fun _ => true),?_⟩; decide +kernel) h
  have rep := PEqualNP.Outside.V_meta_111951__k11_aux.Transfer.relabel_size project _ s1 step
  have eq : (fun x : Fin 6 → Bool => f7 (Function.update (x ∘ project) 2 false)) = PEqualNP.Outside.V_meta_111951__k11_aux.Cofactor.f := funext (by decide +kernel)
  rw [eq] at rep
  have base := PEqualNP.Outside.V_meta_111951__k11_aux.Cofactor.lower s1 rep
  omega
end PEqualNP.Outside.V_meta_111951__k11_aux.Lower

theorem PEqualNP.Outside.V_meta_111951__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073709486076 * 2 ^ 64 + 18444773718806757376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073709486076 * 2 ^ 64 + 18444773718806757376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_111951__k11_aux.Upper.upper,PEqualNP.Outside.V_meta_111951__k11_aux.Lower.lower⟩
