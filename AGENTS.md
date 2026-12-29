# ac-qcomm: Quantum Communication Primitives (QOTP & Teleportation)

For agents picking up work on the AC stack. Working rules: `../ac-core/AGENTS.md`.
The model is `../ac-quantum`, and shared classical resources live in `../ac-std`.

## State

| File | What | Status |
|---|---|---|
| `ACQComm/Resources.lean` | `QCHAN_SEC`, `QCHAN_EAV`, `EPR_PAIR`, plus Bell-pair & Bell-measurement quantum primitives | done |
| `ACQComm/QOTP.lean` | Quantum One-Time Pad (`qotp`, `qotp_secure`, `qotp_secure_holds`) | done |
| `ACQComm/Teleport.lean` | Quantum Teleportation (`teleport`, `teleport_secure`, `teleport_secure_holds`) | done |

## Checking work

`./build.sh` here, then `../ac-core/scripts/stack.sh`.
