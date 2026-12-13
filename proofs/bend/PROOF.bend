import Base
import ./LAWS.bend as L

def L.private_blocked():
  {==}

def L.service_possible():
  {==}

def L.forbidden_anywhere(prefix, suffix):
  match prefix:
    case Nil{}: {==}
    case Con{h, t}:
      match h:
        case L.PQ{}: L.forbidden_anywhere(t, suffix)
        case L.Approved384{}: L.forbidden_anywhere(t, suffix)
        case L.Forbidden256{}: {==}
        case L.Unknown{}: {==}

def L.reject_stale(b, p):
  match b:
    case False{}: {==}
    case True{}: {==}

def L.reject_unpinned(b, f):
  match b:
    case False{}: {==}
    case True{}:
      match f:
        case False{}: {==}
        case True{}: {==}

def L.reject_unbound(f, p):
  {==}

def L.positive_attestation():
  {==}

def L.stop_wipes_each_cell(s, reason):
  {==}

def L.denied_wipes(s, x):
  {==}

def L.reveal_possible(s, x):
  {==}

def L.no_session_no_change(a, proofs, login):
  {==}

def L.no_proofs_no_change(a, login):
  {==}

def L.login_only(k, m, old, login):
  {==}

def L.v2_positive():
  {==}

def L.v2_replay(x):
  {==}

def L.v2_forbidden():
  {==}

def L.v2_shake():
  {==}

def L.v2_sha2():
  {==}

def L.v2_mldsa():
  {==}

def L.v2_mc():
  {==}

def L.v2_frodo():
  {==}

def L.v2_hqc():
  {==}

def L.v2_mlkem():
  {==}

def L.v2_origin():
  {==}

def L.v2_finished():
  {==}
