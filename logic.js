/* Kishechka board game — pure logic, no DOM, no Telegram.
 * Quoridor rules on an 11x14 board: 1 pawn each, on your turn you
 * EITHER move your pawn one square OR place a wall. 15 walls each
 * (parameterised: createGame({walls: N})). A wall is 2 segments
 * long (Quoridor-style) and may never leave either player without
 * a path to the goal (checked with BFS).
 * Win = reach the far row (player: row 0, Kishechka: row 13).
 * The AI is deterministic code, not the chat model. All move
 * generation runs in fixed order, so the same state always gives
 * the same answer.
 *
 * Works in node (module.exports) and in the browser
 * (window.KishechkaBoard). Tested by game/test-logic.js.
 */
(function (global) {
  'use strict';

  var COLS = 11, ROWS = 14, WALLS = 15;
  // WALL_RESERVE: walls kept for the endgame. When the mover has
  // this many walls left or fewer, the search stops considering
  // walls (save them) unless the opponent is one step from winning
  // (then a blocking wall is essential). 15 walls is the count the
  // user picked 2026-12-22 («15 ок стін, спробуєм»); it is a
  // parameter (createGame({walls: N})), not a magic number.
  var WALL_RESERVE = 3;
  var WIN_SCORE = 10000;

  function key(r, c) { return r + ',' + c; }

  function createGame(opts) {
    opts = opts || {};
    var walls = (typeof opts.walls === 'number' && opts.walls >= 0)
      ? opts.walls : WALLS;
    return {
      cols: COLS, rows: ROWS,
      player: { r: ROWS - 1, c: 5, walls: walls },
      her: { r: 0, c: 5, walls: walls },
      hWalls: {}, // "r,c": r in 1..13 (boundary), c in 0..9
      vWalls: {}, // "r,c": r in 0..12, c in 1..10 (boundary)
      turn: 'player', // 'player' | 'her'
      over: false, winner: null, // winner: 'player' | 'her' | null
      moves: 0,
      // Opening book (strategy layer): the name of the opening she
      // is following this game (null = no book), and the index of
      // the next booked move (-1 = the book is abandoned or done).
      // Set by the page at game start (a random pick); tracked by
      // applyAction, so every code path that plays a move keeps it
      // in sync. See OPENINGS / bookMove below.
      opening: opts.opening || null, openingStep: 0
    };
  }

  function clone(s) {
    return {
      cols: s.cols, rows: s.rows,
      player: { r: s.player.r, c: s.player.c, walls: s.player.walls },
      her: { r: s.her.r, c: s.her.c, walls: s.her.walls },
      hWalls: Object.assign({}, s.hWalls),
      vWalls: Object.assign({}, s.vWalls),
      turn: s.turn, over: s.over, winner: s.winner, moves: s.moves,
      opening: s.opening || null,
      openingStep: (typeof s.openingStep === 'number') ? s.openingStep : 0
    };
  }

  // Mirror the board vertically (top <-> bottom) and swap the
  // sides. Used by self-play benchmarks: the AI functions are
  // written for Kishechka (her), so to let one play as the player
  // the state is mirrored, the AI moves as her, and the action is
  // mirrored back. mirrorState(mirrorState(s)) is s again.
  function mirrorState(s) {
    var m = {
      cols: s.cols, rows: s.rows,
      player: { r: ROWS - 1 - s.her.r, c: s.her.c, walls: s.her.walls },
      her: { r: ROWS - 1 - s.player.r, c: s.player.c, walls: s.player.walls },
      hWalls: {}, vWalls: {},
      turn: s.turn === 'player' ? 'her' : 'player',
      over: s.over, winner: null, moves: s.moves
    };
    if (s.winner === 'player') m.winner = 'her';
    else if (s.winner === 'her') m.winner = 'player';
    var k, p;
    for (k in s.hWalls) {
      p = k.split(',');
      m.hWalls[key(ROWS - (+p[0]), +p[1])] = true;
    }
    for (k in s.vWalls) {
      p = k.split(',');
      m.vWalls[key(ROWS - 2 - (+p[0]), +p[1])] = true;
    }
    return m;
  }
  function mirrorAction(a) {
    if (a.type === 'move') return { type: 'move', r: ROWS - 1 - a.r, c: a.c };
    if (a.orient === 'h') return { type: 'wall', orient: 'h', r: ROWS - a.r, c: a.c };
    return { type: 'wall', orient: 'v', r: ROWS - 2 - a.r, c: a.c };
  }

  /* --- edges ------------------------------------------------------- */
  // blocked(s, r, c, dr, dc): moving from (r, c) one step (dr, dc)
  // runs into a wall.
  function blocked(s, r, c, dr, dc) {
    if (dr === -1) { // up: cross the boundary r
      if (r <= 0) return true;
      return !!(s.hWalls[key(r, c)] || s.hWalls[key(r, c - 1)]);
    }
    if (dr === 1) { // down: cross the boundary r+1
      if (r >= ROWS - 1) return true;
      return !!(s.hWalls[key(r + 1, c)] || s.hWalls[key(r + 1, c - 1)]);
    }
    if (dc === -1) { // left: cross the boundary c
      if (c <= 0) return true;
      return !!(s.vWalls[key(r, c)] || s.vWalls[key(r - 1, c)]);
    }
    // right: cross the boundary c+1
    if (c >= COLS - 1) return true;
    return !!(s.vWalls[key(r, c + 1)] || s.vWalls[key(r - 1, c + 1)]);
  }

  /* --- BFS shortest path -------------------------------------------- */
  // Steps from side's pawn to its goal row, ignoring the opponent
  // pawn (it can always be jumped over, so it never blocks a path).
  // Infinity when no path exists.
  // Scratch buffers: BFS is synchronous and never re-entrant, so
  // one shared pair avoids an allocation per call (the hard AI runs
  // thousands of BFS per move).
  var _dist = new Int16Array(COLS * ROWS);
  var _queue = new Int16Array(COLS * ROWS);

  function shortestPath(s, side) {
    var me = side === 'player' ? s.player : s.her;
    var goalRow = side === 'player' ? 0 : ROWS - 1;
    var dist = _dist, q = _queue;
    dist.fill(-1);
    var head = 0, tail = 0;
    var start = me.r * COLS + me.c;
    dist[start] = 0; q[tail++] = start;
    while (head < tail) {
      var cell = q[head++];
      var r = (cell / COLS) | 0, c = cell % COLS;
      var d = dist[cell];
      if (r === goalRow) return d;
      var n;
      if (r > 0 && !blocked(s, r, c, -1, 0)) {
        n = cell - COLS;
        if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; }
      }
      if (r < ROWS - 1 && !blocked(s, r, c, 1, 0)) {
        n = cell + COLS;
        if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; }
      }
      if (c > 0 && !blocked(s, r, c, 0, -1)) {
        n = cell - 1;
        if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; }
      }
      if (c < COLS - 1 && !blocked(s, r, c, 0, 1)) {
        n = cell + 1;
        if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; }
      }
    }
    return Infinity;
  }

  /* --- walls -------------------------------------------------------- */
  // A wall is legal when it is in bounds, does not overlap or cross
  // an existing wall, and leaves both players a path to the goal.
  function wallLegal(s, orient, r, c) {
    if (orient === 'h') {
      if (r < 1 || r > ROWS - 1 || c < 0 || c > COLS - 2) return false;
      if (s.hWalls[key(r, c - 1)] || s.hWalls[key(r, c)]
          || s.hWalls[key(r, c + 1)]) return false;
      if (s.vWalls[key(r - 1, c + 1)]) return false; // crossing
    } else {
      if (r < 0 || r > ROWS - 2 || c < 1 || c > COLS - 1) return false;
      if (s.vWalls[key(r - 1, c)] || s.vWalls[key(r, c)]
          || s.vWalls[key(r + 1, c)]) return false;
      if (s.hWalls[key(r + 1, c - 1)]) return false; // crossing
    }
    var t = clone(s);
    if (orient === 'h') t.hWalls[key(r, c)] = true;
    else t.vWalls[key(r, c)] = true;
    return shortestPath(t, 'player') !== Infinity
      && shortestPath(t, 'her') !== Infinity;
  }

  /* --- pawn moves --------------------------------------------------- */
  var DIRS = [[-1, 0], [0, 1], [1, 0], [0, -1]]; // up, right, down, left

  function pawnMoves(s, side) {
    var me = side === 'player' ? s.player : s.her;
    var opp = side === 'player' ? s.her : s.player;
    var moves = [];
    for (var i = 0; i < 4; i++) {
      var dr = DIRS[i][0], dc = DIRS[i][1];
      var nr = me.r + dr, nc = me.c + dc;
      if (nr < 0 || nr >= ROWS || nc < 0 || nc >= COLS) continue;
      if (blocked(s, me.r, me.c, dr, dc)) continue;
      if (nr === opp.r && nc === opp.c) {
        // Facing the opponent: jump straight over, or sidestep
        // diagonally when the straight jump is blocked (wall or edge).
        var jr = opp.r + dr, jc = opp.c + dc;
        if (jr >= 0 && jr < ROWS && jc >= 0 && jc < COLS
            && !blocked(s, opp.r, opp.c, dr, dc)) {
          moves.push({ type: 'move', r: jr, c: jc });
        } else {
          var perp = dr !== 0 ? [[0, 1], [0, -1]] : [[-1, 0], [1, 0]];
          for (var j = 0; j < 2; j++) {
            var sr = opp.r + perp[j][0], sc = opp.c + perp[j][1];
            if (sr < 0 || sr >= ROWS || sc < 0 || sc >= COLS) continue;
            if (blocked(s, opp.r, opp.c, perp[j][0], perp[j][1])) continue;
            moves.push({ type: 'move', r: sr, c: sc });
          }
        }
      } else {
        moves.push({ type: 'move', r: nr, c: nc });
      }
    }
    return moves;
  }

  // All legal actions for a side, fixed order: pawn moves first
  // (up, right, down, left), then horizontal walls row-major, then
  // vertical walls row-major. Deterministic by construction.
  function legalActions(s, side) {
    var acts = pawnMoves(s, side);
    var me = side === 'player' ? s.player : s.her;
    if (me.walls > 0) {
      var r, c;
      for (r = 1; r <= ROWS - 1; r++) {
        for (c = 0; c <= COLS - 2; c++) {
          if (wallLegal(s, 'h', r, c)) {
            acts.push({ type: 'wall', orient: 'h', r: r, c: c });
          }
        }
      }
      for (r = 0; r <= ROWS - 2; r++) {
        for (c = 1; c <= COLS - 1; c++) {
          if (wallLegal(s, 'v', r, c)) {
            acts.push({ type: 'wall', orient: 'v', r: r, c: c });
          }
        }
      }
    }
    return acts;
  }

  function applyAction(s, side, action) {
    var me = side === 'player' ? s.player : s.her;
    if (action.type === 'move') {
      me.r = action.r; me.c = action.c;
    } else {
      if (action.orient === 'h') s.hWalls[key(action.r, action.c)] = true;
      else s.vWalls[key(action.r, action.c)] = true;
      me.walls -= 1;
    }
    s.moves += 1;
    var goalRow = side === 'player' ? 0 : ROWS - 1;
    if (me.r === goalRow) {
      s.over = true; s.winner = side;
    }
    // Opening-book tracking (strategy layer): applyAction is the
    // single place every move goes through (page, worker, search
    // clones, tests), so it keeps the book in sync. When she plays
    // the next booked move, the step advances; when she plays
    // anything else, the book is abandoned (-1). The opponent's
    // moves never touch it. Search clones mutate only the clone.
    if (side === 'her' && s.opening && typeof s.openingStep === 'number'
        && s.openingStep >= 0 && OPENINGS[s.opening]
        && s.openingStep < OPENINGS[s.opening].length) {
      var booked = OPENINGS[s.opening][s.openingStep];
      var same = action.type === booked.type
        && action.r === booked.r && action.c === booked.c
        && (action.type === 'move' || action.orient === booked.orient);
      s.openingStep = same ? s.openingStep + 1 : -1;
    }
    s.turn = side === 'player' ? 'her' : 'player';
    return s;
  }

  function applyClone(s, side, action) {
    return applyAction(clone(s), side, action);
  }

  /* --- evaluation (her perspective) ---------------------------------- */
  // Higher is better for Kishechka: her path short, the player's
  // path long, and walls kept in hand.
  function evaluate(s) {
    if (s.her.r === ROWS - 1) return WIN_SCORE;
    if (s.player.r === 0) return -WIN_SCORE;
    var hp = shortestPath(s, 'her');
    var pp = shortestPath(s, 'player');
    if (hp === Infinity) return WIN_SCORE; // cannot happen: walls keep paths
    if (pp === Infinity) return -WIN_SCORE;
    // A one-step win on the side to move is terminal: the player
    // wins on this turn when pp is 1 (she has no move left to stop
    // it), and she wins on this turn when hp is 1. Without this,
    // a 1-ply search walks toward its own goal while the player
    // is one step from winning.
    if (s.turn === 'player' && pp === 1) return -WIN_SCORE;
    if (s.turn === 'her' && hp === 1) return WIN_SCORE;
    return (pp - hp) + 0.25 * s.her.walls;
  }

  /* --- expert AI: improved eval + pruned candidates + alpha-beta - */
  // Goal-distance maps: BFS from the goal row. out[cell] = steps
  // from cell to side's goal row (-1 = unreachable). Returns the
  // pawn's distance (Infinity when no path). Two scratch buffers,
  // because the eval needs both sides' maps at once.
  var _gA = new Int16Array(COLS * ROWS);
  var _gB = new Int16Array(COLS * ROWS);
  var _onA = new Uint8Array(COLS * ROWS); // cells on a path
  var _onB = new Uint8Array(COLS * ROWS);

  function goalDistMap(s, side, out) {
    var goalRow = side === 'player' ? 0 : ROWS - 1;
    var dist = out, q = _queue;
    dist.fill(-1);
    var head = 0, tail = 0;
    for (var c = 0; c < COLS; c++) {
      var cell = goalRow * COLS + c;
      dist[cell] = 0; q[tail++] = cell;
    }
    while (head < tail) {
      var cur = q[head++];
      var r = (cur / COLS) | 0, cc = cur % COLS;
      var d = dist[cur];
      var n;
      if (r > 0 && !blocked(s, r, cc, -1, 0)) { n = cur - COLS; if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; } }
      if (r < ROWS - 1 && !blocked(s, r, cc, 1, 0)) { n = cur + COLS; if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; } }
      if (cc > 0 && !blocked(s, r, cc, 0, -1)) { n = cur - 1; if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; } }
      if (cc < COLS - 1 && !blocked(s, r, cc, 0, 1)) { n = cur + 1; if (dist[n] < 0) { dist[n] = d + 1; q[tail++] = n; } }
    }
    var me = side === 'player' ? s.player : s.her;
    var pd = dist[me.r * COLS + me.c];
    return pd < 0 ? Infinity : pd;
  }

  // Cells on one shortest path (pawn -> goal), derived from a
  // goal-distance map. Returns an array of cell indices, or null.
  function pathCellsFromMap(dist, s, side) {
    var me = side === 'player' ? s.player : s.her;
    var r = me.r, c = me.c, d = dist[r * COLS + c];
    if (d < 0) return null;
    var path = [r * COLS + c];
    while (d > 0) {
      var found = false;
      for (var i = 0; i < 4; i++) {
        var nr = r + DIRS[i][0], nc = c + DIRS[i][1];
        if (nr < 0 || nr >= ROWS || nc < 0 || nc >= COLS) continue;
        if (blocked(s, r, c, DIRS[i][0], DIRS[i][1])) continue;
        if (dist[nr * COLS + nc] === d - 1) {
          r = nr; c = nc; d--; path.push(r * COLS + c); found = true; break;
        }
      }
      if (!found) return null; // unreachable: cannot happen on a legal board
    }
    return path;
  }

  // Improved evaluation (her perspective). The old evaluate() is
  // only a path-length difference; this one also counts mobility
  // (legal pawn moves), path flexibility (cells reachable within
  // the shortest-path length — how many alternative routes exist),
  // and walls in hand (both sides). Path difference still
  // dominates; the rest are tie-breakers that keep her from
  // walking into a funnel.
  // Expert eval: path-length difference plus the wall
  // difference (her walls minus the player's walls — a wall in
  // hand is blocking power, so the side with more walls left is
  // ahead). Mobility and "path flexibility" (cells within the
  // path length) were tried and REMOVED: measured in the 2-ply
  // hard structure they made the eval lose 0-2 to the crude eval,
  // while the plain path+wall-difference eval tied it 1-1. The
  // flexibility term was the worst offender — it counts cells
  // within the path length, so it shrinks as a pawn advances and
  // penalises walking toward the goal. The expert's strength
  // comes from the deeper search (depth 4), not from extra terms.
  //
  // Forward-progress tie-breaker (2026-12-22, oscillation fix):
  // +0.05 * (her.r + player.r). The path term alone is FLAT for
  // sideways moves — stepping left or right along a wall leaves
  // the shortest-path length unchanged, so a forward step and a
  // sideways shuffle score the same and the search can alternate
  // left/right forever (reproduced 2026-12-22: at hp=1 she
  // sidestepped to another hp=1 cell instead of taking the
  // detour, because the player's wall reply made the forward
  // line look worse within the horizon). The row term makes
  // advancing strictly better than shuffling when the path
  // lengths are equal, and it survives the opponent's reply
  // (the opponent cannot change her row). It is small (at most
  // 0.65 total, under one path step), so it never overrides a
  // real path difference — it only breaks ties.
  function evaluateExpert(s) {
    if (s.her.r === ROWS - 1) return WIN_SCORE;
    if (s.player.r === 0) return -WIN_SCORE;
    var hp = goalDistMap(s, 'her', _gA);
    var pp = goalDistMap(s, 'player', _gB);
    if (hp === Infinity) return WIN_SCORE;
    if (pp === Infinity) return -WIN_SCORE;
    if (s.turn === 'player' && pp === 1) return -WIN_SCORE;
    if (s.turn === 'her' && hp === 1) return WIN_SCORE;
    return (pp - hp) + 0.25 * (s.her.walls - s.player.walls)
      + 0.05 * (s.her.r + s.player.r);
  }

  // Pruned candidate actions for the search: all pawn moves, plus
  // the walls that matter — the ones touching either side's
  // shortest path or sitting next to either pawn. The full wall
  // list (~260) is what makes legalActions() cost ~28 ms; the
  // pruned list is ~20-40 and costs ~0.3 ms. Legality (the BFS
  // "leaves a path" check) is NOT done here — only bounds,
  // overlap and crossing, which are O(1). The search validates a
  // wall with wallLegal() lazily, when it actually tries to play
  // it. Walls are relevance-ordered: blocking the opponent's path
  // first, then the mover's own path, then near a pawn.
  function candidateActions(s, side) {
    var acts = pawnMoves(s, side);
    var me = side === 'player' ? s.player : s.her;
    var opp = side === 'player' ? s.her : s.player;
    if (me.walls <= 0) return acts;
    goalDistMap(s, 'player', _gA);
    goalDistMap(s, 'her', _gB);
    var pPath = pathCellsFromMap(_gA, s, 'player');
    var hPath = pathCellsFromMap(_gB, s, 'her');
    _onA.fill(0); _onB.fill(0);
    var i;
    if (pPath) for (i = 0; i < pPath.length; i++) _onA[pPath[i]] = 1;
    if (hPath) for (i = 0; i < hPath.length; i++) _onB[hPath[i]] = 1;
    var oppOn = side === 'player' ? _onB : _onA;
    var ownOn = side === 'player' ? _onA : _onB;
    function nearPawn(r, c) {
      var cells = [[r - 1, c], [r - 1, c + 1], [r, c], [r, c + 1]];
      for (var k = 0; k < 4; k++) {
        var cr = cells[k][0], cc = cells[k][1];
        if (Math.abs(cr - me.r) <= 1 && Math.abs(cc - me.c) <= 1) return true;
        if (Math.abs(cr - opp.r) <= 1 && Math.abs(cc - opp.c) <= 1) return true;
      }
      return false;
    }
    function wallScore(orient, r, c) {
      var cells;
      if (orient === 'h') cells = [[r - 1, c], [r - 1, c + 1], [r, c], [r, c + 1]];
      else cells = [[r, c - 1], [r, c], [r + 1, c - 1], [r + 1, c]];
      var touchesOpp = false, touchesOwn = false;
      for (var k = 0; k < 4; k++) {
        var cr = cells[k][0], cc = cells[k][1];
        if (cr < 0 || cr >= ROWS || cc < 0 || cc >= COLS) continue;
        var idx = cr * COLS + cc;
        if (oppOn[idx]) touchesOpp = true;
        if (ownOn[idx]) touchesOwn = true;
      }
      if (touchesOpp) return 0;
      if (touchesOwn) return 1;
      if (nearPawn(r, c)) return 2;
      return -1;
    }
    var walls = [];
    var r, c, sc;
    for (r = 1; r <= ROWS - 1; r++) {
      for (c = 0; c <= COLS - 2; c++) {
        if (s.hWalls[key(r, c - 1)] || s.hWalls[key(r, c)] || s.hWalls[key(r, c + 1)]) continue;
        if (s.vWalls[key(r - 1, c + 1)]) continue;
        sc = wallScore('h', r, c);
        if (sc >= 0) walls.push({ a: { type: 'wall', orient: 'h', r: r, c: c }, s: sc, o: r * COLS + c });
      }
    }
    for (r = 0; r <= ROWS - 2; r++) {
      for (c = 1; c <= COLS - 1; c++) {
        if (s.vWalls[key(r - 1, c)] || s.vWalls[key(r, c)] || s.vWalls[key(r + 1, c)]) continue;
        if (s.hWalls[key(r + 1, c - 1)]) continue;
        sc = wallScore('v', r, c);
        if (sc >= 0) walls.push({ a: { type: 'wall', orient: 'v', r: r, c: c }, s: sc, o: r * COLS + c });
      }
    }
    walls.sort(function (x, y) { return x.s !== y.s ? x.s - y.s : x.o - y.o; });
    // Wall reserve (strategy layer): when the mover has
    // WALL_RESERVE walls left or fewer, save them for the
    // endgame — return pawn moves only. Exception: the opponent
    // is one step from winning, then a blocking wall is
    // essential and the reserve does not apply. This feeds the
    // root and every search node, so the search never burns the
    // last walls deep in the tree either.
    var oppPathLen = side === 'player'
      ? (hPath ? hPath.length - 1 : Infinity)
      : (pPath ? pPath.length - 1 : Infinity);
    if (me.walls > WALL_RESERVE || oppPathLen <= 1) {
      var cap = 48;
      for (i = 0; i < walls.length && i < cap; i++) acts.push(walls[i].a);
    }
    return acts;
  }

  /* --- strategy layer: opening book + fast path + principles ----- */
  // Honest note first: there is NO chess-like opening book for
  // Quoridor — no tournament databases, no published analysis.
  // The named openings below are community folklore (playblocade
  // blog, thequoridor.com, Wikipedia), mostly uncited, and they
  // are ADAPTED to this 11x14 board (she starts (0,5), the player
  // (13,5), centre column 5, race 13 steps), not literal 9x9
  // lines. The book is a thin guide on top of the search, not a
  // replacement: a booked move is played only while it is still
  // legal and still does not lengthen her own path; the moment it
  // stops applying, the book is abandoned and the search decides.
  //
  // Data that shapes the layer (33,165 ranked games, playblocade):
  // the single biggest opening mistake is a wall too early —
  // players who place their first wall in the first four plies
  // win 41.9%; players who hold off past ply 26 win 59.9%.
  // Principles encoded here and in the search: walk first, wall
  // later (centre keeps both flanks open); only wall when it adds
  // >= 2 squares to the opponent's route (the eval already rates
  // a +2 wall above a walk and a +1 wall below one — see
  // evaluateExpert); walls anchored on an edge or extending a
  // fence work together (a small ordering bonus in staticScore);
  // keep WALL_RESERVE walls for the endgame; race (walk, don't
  // wall) when ahead (closing mode).
  //
  // Coordinates are HER moves in order (she moves second, so her
  // 1st move is ply 2). Walls are placed where they do NOT block
  // her own route down column 5: Shiller / Stonewall build the
  // fence BEHIND her (boundary 3, she is already past it); Reed
  // and Gap leave column 5 open; Ala is a flank box, not a
  // central one (a central box would block her own column 5).
  var OPENINGS = {
    // Standard: both pawns march straight up the middle. 94.3%
    // of first moves are a pawn straight ahead; 77.6% of ranked
    // games open with the identical 4-move sequence.
    standard: [
      { type: 'move', r: 1, c: 5 },
      { type: 'move', r: 2, c: 5 },
      { type: 'move', r: 3, c: 5 },
      { type: 'move', r: 4, c: 5 }
    ],
    // Shiller: advance 3 times, then a wall behind her own pawn.
    shiller: [
      { type: 'move', r: 1, c: 5 },
      { type: 'move', r: 2, c: 5 },
      { type: 'move', r: 3, c: 5 },
      { type: 'wall', orient: 'h', r: 3, c: 4 }
    ],
    // Reed: two horizontal walls early on the opponent's side
    // with a single gap in the middle (column 5). Funnels the
    // player through the gap.
    reed: [
      { type: 'wall', orient: 'h', r: 10, c: 3 },
      { type: 'wall', orient: 'h', r: 10, c: 6 },
      { type: 'move', r: 1, c: 5 },
      { type: 'move', r: 2, c: 5 }
    ],
    // Stonewall: a horizontal fence behind her, forcing a long
    // detour to an edge. Three walls at boundary 3 (she is
    // already past it), covering columns 2-7.
    stonewall: [
      { type: 'move', r: 1, c: 5 },
      { type: 'move', r: 2, c: 5 },
      { type: 'move', r: 3, c: 5 },
      { type: 'wall', orient: 'h', r: 3, c: 4 },
      { type: 'wall', orient: 'h', r: 3, c: 6 },
      { type: 'wall', orient: 'h', r: 3, c: 2 }
    ],
    // Ala: a box. Adapted as a flank box (rows 6-8, columns
    // 2-3) — a central box would block her own column 5.
    ala: [
      { type: 'move', r: 1, c: 5 },
      { type: 'wall', orient: 'h', r: 6, c: 2 },
      { type: 'wall', orient: 'h', r: 8, c: 2 },
      { type: 'wall', orient: 'v', r: 6, c: 2 },
      { type: 'wall', orient: 'v', r: 6, c: 4 }
    ],
    // Gap / anti-gap: two walls with a deliberate gap in the
    // middle (column 5), closed later by the search.
    gap: [
      { type: 'move', r: 1, c: 5 },
      { type: 'move', r: 2, c: 5 },
      { type: 'wall', orient: 'h', r: 7, c: 2 },
      { type: 'wall', orient: 'h', r: 7, c: 6 }
    ],
    // Sidewall: walls along the left edge, squeezing the
    // opponent's route to one side.
    sidewall: [
      { type: 'move', r: 1, c: 5 },
      { type: 'wall', orient: 'v', r: 2, c: 2 },
      { type: 'wall', orient: 'v', r: 4, c: 2 },
      { type: 'move', r: 2, c: 5 }
    ]
  };
  var OPENING_NAMES = ['standard', 'shiller', 'reed', 'stonewall',
    'ala', 'gap', 'sidewall'];
  // Random pick at game start (the user asked for a random
  // opening, "нехай просто рандомну обирає"). rng is optional
  // (defaults to Math.random); tests pass a seeded one.
  function pickOpening(rng) {
    var r = (typeof rng === 'function') ? rng() : Math.random();
    return OPENING_NAMES[Math.floor(r * OPENING_NAMES.length)
      % OPENING_NAMES.length];
  }
  // The next booked move, or null when the book does not apply.
  // Pure (no mutation): the step advances in applyAction when
  // the move is played. A booked move is played only while it is
  // still legal and still does not lengthen her own shortest
  // path — the moment the opponent's play breaks it (a wall on
  // her route, a displaced pawn), the book returns null and the
  // search takes over.
  function bookMove(s) {
    if (!s || s.turn !== 'her' || !s.opening || !OPENINGS[s.opening]) return null;
    var step = (typeof s.openingStep === 'number') ? s.openingStep : 0;
    var book = OPENINGS[s.opening];
    if (step < 0 || step >= book.length) return null;
    var mv = book[step];
    var hpBefore = shortestPath(s, 'her');
    if (mv.type === 'move') {
      var legal = pawnMoves(s, 'her').some(function (m) {
        return m.r === mv.r && m.c === mv.c;
      });
      if (!legal) return null;
      var t = applyClone(s, 'her', mv);
      if (shortestPath(t, 'her') > hpBefore) return null;
      return mv;
    }
    if (!wallLegal(s, mv.orient, mv.r, mv.c)) return null;
    var t2 = applyClone(s, 'her', mv);
    if (shortestPath(t2, 'her') > hpBefore) return null;
    return mv;
  }

  // Fast path for trivial positions (user feedback 2026-12-22:
  // she thought ~2 s on an empty board where the move is just
  // the shortest path). When no wall clearly beats walking — the
  // best wall's 1-ply eval is not more than a small margin above
  // the best walk's — return the walk immediately, no search.
  // A +2 wall beats the walk by ~0.75 in the eval and triggers
  // the search; a +1 wall rates below the walk and never does.
  // Costs ~10-20 ms (one 1-ply pass over the pruned candidates),
  // so the opening moves are near-instant instead of 2 s.
  function fastRaceMove(s) {
    var moves = pawnMoves(s, 'her');
    if (moves.length === 0) return null;
    var bestWalk = null, bestWalkEv = -Infinity, i, j;
    for (i = 0; i < moves.length; i++) {
      var ev = evaluateExpert(applyClone(s, 'her', moves[i]));
      if (ev > bestWalkEv) { bestWalkEv = ev; bestWalk = moves[i]; }
    }
    if (!bestWalk) return null;
    // The walk must be a real advance, not a shuffle.
    var hp = shortestPath(s, 'her');
    if (shortestPath(applyClone(s, 'her', bestWalk), 'her') >= hp) return null;
    var bestWallEv = -Infinity;
    var cands = candidateActions(s, 'her');
    for (j = 0; j < cands.length; j++) {
      var a = cands[j];
      if (a.type !== 'wall') continue;
      if (!wallLegal(s, a.orient, a.r, a.c)) continue;
      var ev2 = evaluateExpert(applyClone(s, 'her', a));
      if (ev2 > bestWallEv) bestWallEv = ev2;
    }
    if (bestWallEv <= bestWalkEv + 0.25) return bestWalk;
    return null; // a wall might be better — run the full search
  }

  // Expert: the single playable mode. Iterative-deepening
  // alpha-beta over the pruned candidate set, scored by the
  // improved eval. Chosen over MCTS (UCT): MCTS was built first
  // and measured — at 3000 iterations it lost to the old hard
  // level 1-3 as her and 0-4 as the player, and even to the greedy
  // level 1-3 as her. The thin tree (~60 visits per root action)
  // plus a noisy playout could not beat an exhaustive 2-ply
  // search. Alpha-beta is exhaustive at its depth, deterministic,
  // and directly optimises the eval that is the strongest part.
  //
  // Before the search, the strategy layer (OPENINGS / bookMove /
  // fastRaceMove): a booked opening move or a trivial race walk
  // returns immediately, so the opening and pure-race positions
  // never pay the 2 s search. The search only runs when a wall
  // might actually be better.
  //
  // Search: depth 2, then 3, then 4, inside a hard time budget
  // (opts.ms, default 2000). If a depth does not finish in time,
  // the previous depth's move stands, so a move always comes back.
  // Branching is the top K actions per node (opts.branch, default
  // 12: all pawn moves plus the best walls), ordered by a cheap
  // static score — pawn steps by row gain, walls by whether they
  // touch the opponent's shortest path or sit near a pawn — so
  // the cutoffs land early. Walls are legality-checked lazily,
  // only when they reach the top K. A wall that would disconnect
  // a player is never applied (the search would score it as a
  // win for the other side).
  var expertStats = { depth: 0, ms: 0, nodes: 0 };
  var _AB_TIMEOUT = {};
  // Anti-repetition (2026-12-22, oscillation fix): a search line
  // where her pawn revisits a square it already occupied on that
  // line is worth REP_PENALTY less. The penalty is applied to the
  // line's value, so the maximiser avoids lines where she wastes
  // moves and the minimiser prefers them. It is smaller than one
  // path step (1.0), so it never overrides a real win or a real
  // path difference — it only breaks the left-right shuffle.
  // The tracked line is seeded with her starting square, so a
  // "step away and come back" inside the horizon is caught. A
  // backtrack across turns (she moved left last turn, right this
  // turn) is not visible to the search — the row tie-breaker in
  // evaluateExpert and the deeper search handle that one.
  var REP_PENALTY = 0.5;
  function aiExpert(s, opts) {
    opts = opts || {};
    if (s.over) return null;
    var budgetMs = opts.ms || 2000;
    // Branch 8, depth 6 (2026-12-22, user-approved 2 s budget):
    // at branch 12 the depth-5 search never finishes inside 2000 ms
    // (measured: it times out at depth 4, so the extra time bought
    // nothing). At branch 8, depth 5 finishes in ~0.4-0.8 s and
    // depth 6 in ~1.3 s on the endgame; at branch 6, depth 6-7 fits
    // but only the top 2 walls survive the prune. Branch 8 is the
    // measured sweet spot (see the depth probe in GAME.md).
    var BRANCH = opts.branch || 8;
    var t0 = Date.now();
    var deadline = t0 + budgetMs;
    var nodes = 0;
    var maxDepth = opts.maxDepth || 6;

    function staticScore(state, side, a) {
      var me = side === 'player' ? state.player : state.her;
      if (a.type === 'move') {
        var goalRow = side === 'player' ? 0 : ROWS - 1;
        var rowGain = Math.abs(me.r - goalRow) - Math.abs(a.r - goalRow);
        return rowGain * 2 + (a.r === goalRow ? 10 : 0);
      }
      // Wall: +3 if it touches the opponent's shortest path,
      // +1 if it sits near either pawn. The path cells are in
      // _onA (player) / _onB (her), filled by candidateActions.
      var oppOn = side === 'her' ? _onA : _onB;
      var cells = a.orient === 'h'
        ? [[a.r - 1, a.c], [a.r - 1, a.c + 1], [a.r, a.c], [a.r, a.c + 1]]
        : [[a.r, a.c - 1], [a.r, a.c], [a.r + 1, a.c - 1], [a.r + 1, a.c]];
      var touches = false;
      for (var i = 0; i < 4; i++) {
        var cr = cells[i][0], cc = cells[i][1];
        if (cr < 0 || cr >= ROWS || cc < 0 || cc >= COLS) continue;
        if (oppOn[cr * COLS + cc]) { touches = true; break; }
      }
      var near = false;
      var opp = side === 'player' ? state.her : state.player;
      for (var j = 0; j < 4; j++) {
        var wr = cells[j][0], wc = cells[j][1];
        if (Math.abs(wr - me.r) <= 1 && Math.abs(wc - me.c) <= 1) { near = true; break; }
        if (Math.abs(wr - opp.r) <= 1 && Math.abs(wc - opp.c) <= 1) { near = true; break; }
      }
      // Fence bonus (strategy layer): +1 when the wall is
      // anchored on the board edge or extends an existing wall
      // of the same orientation — walls work together as a
      // fence; a lone wall in open space is easy to walk around.
      var anchored = false;
      if (a.orient === 'h') {
        if (a.c === 0 || a.c === COLS - 2) anchored = true;
        else if (state.hWalls[key(a.r, a.c - 2)]
          || state.hWalls[key(a.r, a.c + 2)]) anchored = true;
      } else {
        if (a.r === 0 || a.r === ROWS - 2) anchored = true;
        else if (state.vWalls[key(a.r - 2, a.c)]
          || state.vWalls[key(a.r + 2, a.c)]) anchored = true;
      }
      return (touches ? 3 : 0) + (near ? 1 : 0) + (anchored ? 1 : 0);
    }

    function orderedMoves(state, side) {
      var cands = candidateActions(state, side);
      // Pawn moves ALWAYS come first: they are few (~4) and
      // advancing is fundamental. A pure static sort lets walls
      // (score 3 for touching the opponent's path) crowd the pawn
      // steps (score 2) out of the top K entirely, and the search
      // then never considers walking at all.
      var pawns = [], walls = [];
      for (var i = 0; i < cands.length; i++) {
        if (cands[i].type === 'move') pawns.push(cands[i]);
        else walls.push({ a: cands[i], sc: staticScore(state, side, cands[i]) });
      }
      walls.sort(function (x, y) { return y.sc - x.sc; });
      var out = pawns.slice();
      for (var k = 0; k < walls.length && out.length < BRANCH; k++) {
        var a = walls[k].a;
        if (!wallLegal(state, a.orient, a.r, a.c)) continue;
        out.push(a);
      }
      return out;
    }

    function alphabeta(state, depth, alpha, beta, maximizing, rep) {
      if (Date.now() >= deadline) throw _AB_TIMEOUT;
      nodes++;
      var ev = evaluateExpert(state);
      if (Math.abs(ev) >= WIN_SCORE / 2) return ev;
      if (depth === 0) return ev;
      var side = maximizing ? 'her' : 'player';
      var moves = orderedMoves(state, side);
      if (moves.length === 0) return ev;
      if (maximizing) {
        var value = -Infinity;
        for (var i = 0; i < moves.length; i++) {
          var a = moves[i];
          var dest = a.type === 'move' ? a.r * COLS + a.c : -1;
          var isRep = dest >= 0 && rep.indexOf(dest) !== -1;
          var rep2 = dest >= 0 && !isRep ? rep.concat([dest]) : rep;
          var v = alphabeta(applyClone(state, side, a), depth - 1, alpha, beta, false, rep2);
          if (isRep) v -= REP_PENALTY;
          if (v > value) value = v;
          if (value > alpha) alpha = value;
          if (alpha >= beta) break;
        }
        return value;
      }
      var value2 = Infinity;
      for (var j = 0; j < moves.length; j++) {
        var v2 = alphabeta(applyClone(state, side, moves[j]), depth - 1, alpha, beta, true, rep);
        if (v2 < value2) value2 = v2;
        if (value2 < beta) beta = value2;
        if (alpha >= beta) break;
      }
      return value2;
    }

    // An immediate win is returned at once, no search needed.
    var rootActs = candidateActions(s, 'her');
    for (var i = 0; i < rootActs.length; i++) {
      var t = applyClone(s, 'her', rootActs[i]);
      if (t.over && t.winner === 'her') return rootActs[i];
    }

    // Strategy layer, before the search — both are instant, so
    // trivial positions never pay the 2 s search:
    // 1. Opening book: a booked move, while it still applies.
    // 2. Fast path: a pure race where no wall clearly beats
    //    walking the shortest path.
    var bm = bookMove(s);
    if (bm) return bm;
    var fm = fastRaceMove(s);
    if (fm) return fm;

    // Closing mode (2026-12-22, oscillation fix): when she is
    // close to the goal she must WALK, not place walls. The search
    // otherwise stalls by walling: lengthening the player's path
    // scores the same as shortening hers, so it prefers a wall
    // over the detour — and the player keeps walling her final
    // step while she stands still (reproduced 2026-12-22: at
    // hp=1-3 she placed walls for 10+ turns while her path grew
    // to 29 steps). Two cases:
    //  (a) clean endgame: hp <= 4 and she wins the race (hp <= pp)
    //      — walking wins outright, there is nothing to gain by
    //      walling;
    //  (b) last rows: she is in the final 4 rows and the player
    //      is not about to win (pp >= 4) — walk around the wall
    //      instead of stalling, even when her path is long because
    //      the player walled her in; walling back only burns her
    //      own turns.
    // The filter lifts when the player is close to winning (then
    // she must block instead) or when she is far from the goal.
    function closingMode(state) {
      var hp0 = goalDistMap(state, 'her', _gA);
      var pp0 = goalDistMap(state, 'player', _gB);
      if (hp0 === Infinity || pp0 === Infinity) return false;
      if (hp0 <= 4 && hp0 <= pp0) return true;
      if (state.her.r >= ROWS - 4 && pp0 >= 4) return true;
      return false;
    }

    // Root moves are ordered by their TRUE 1-ply eval, not the
    // static score: the static score cannot tell which wall
    // actually lengthens the opponent's path, so the best wall
    // can fall out of the top K and the search never sees it.
    // Ranking the ~50 candidates by 1-ply eval costs ~12 ms
    // once, at the root only; deeper nodes keep the cheap order.
    function rootOrderedMoves(state) {
      var cands = candidateActions(state, 'her');
      if (closingMode(state)) {
        // Walk, do not wall: only pawn moves reach the search.
        cands = cands.filter(function (a) { return a.type === 'move'; });
      }
      var scored = [];
      for (var i = 0; i < cands.length; i++) {
        var a = cands[i];
        if (a.type === 'wall' && !wallLegal(state, a.orient, a.r, a.c)) continue;
        scored.push({ a: a, sc: evaluateExpert(applyClone(state, 'her', a)) });
      }
      scored.sort(function (x, y) { return y.sc - x.sc; });
      var out = [];
      for (var k = 0; k < scored.length && out.length < BRANCH; k++) out.push(scored[k].a);
      return out;
    }

    var bestMove = null, reachedDepth = 0;
    // The repetition line starts on her current square, so a
    // "step away and come back" inside the horizon is penalised.
    var rep0 = [s.her.r * COLS + s.her.c];
    for (var depth = 2; depth <= maxDepth; depth++) {
      var alpha = -Infinity, beta = Infinity;
      var depthBest = null, depthBestVal = -Infinity;
      try {
        var moves = rootOrderedMoves(s);
        for (var m = 0; m < moves.length; m++) {
          var child = applyClone(s, 'her', moves[m]);
          var d0 = moves[m].type === 'move' ? moves[m].r * COLS + moves[m].c : -1;
          var rep1 = d0 >= 0 ? rep0.concat([d0]) : rep0;
          var val = alphabeta(child, depth - 1, alpha, beta, false, rep1);
          if (val > depthBestVal) { depthBestVal = val; depthBest = moves[m]; }
          if (depthBestVal > alpha) alpha = depthBestVal;
        }
      } catch (e) {
        if (e !== _AB_TIMEOUT) throw e;
        break; // out of time: keep the previous depth's move
      }
      if (depthBest) { bestMove = depthBest; reachedDepth = depth; }
      if (Date.now() >= deadline) break;
    }
    expertStats.depth = reachedDepth;
    expertStats.ms = Date.now() - t0;
    expertStats.nodes = nodes;
    if (bestMove) return bestMove;
    return rootActs[0] || null;
  }

  // Deliberate taunt (2026-12-22, user's decision): when she has a
  // BIG advantage she may walk back and forth in front of the goal
  // line for a couple of moves, as if teasing the opponent, before
  // winning. This is character, not a bug — a separate path from
  // the accidental shuffle (which the eval tie-breaker and the
  // anti-repetition penalty fix). The taunt is a page-level
  // feature: the page owns the counter (at most TAUNT_MAX_MOVES
  // per game) and the occasion roll; this function only answers
  // "is the position safe to taunt in, and which sideways step?"
  //
  // Safety threshold (conservative, documented): her shortest path
  // at most TAUNT_MAX_HP (2) while the player's is at least
  // TAUNT_MIN_PP (6). After at most 3 wasted moves the player is
  // still at least 3 steps away while she is at most 2, so the
  // player cannot catch up or win in the meantime. The page
  // re-checks this before EVERY taunt move (the player may wall
  // her during the taunt) and aborts the taunt the moment the
  // position stops qualifying.
  var TAUNT_MAX_HP = 2;
  var TAUNT_MIN_PP = 6;
  var TAUNT_MAX_MOVES = 3;
  function tauntMove(s, dir) {
    if (s.over || s.turn !== 'her') return null;
    var hp = goalDistMap(s, 'her', _gA);
    var pp = goalDistMap(s, 'player', _gB);
    if (hp === Infinity || pp === Infinity) return null;
    if (hp > TAUNT_MAX_HP || pp < TAUNT_MIN_PP) return null;
    // A sideways pawn step (same row) whose destination is still
    // at most TAUNT_MAX_HP from the goal. Prefer the given
    // direction (the page alternates it, so she walks back and
    // forth); fall back to the other side at the board edge.
    var dist = _gA; // her goal-distance map, just filled above
    var dirs = dir > 0 ? [1, -1] : [-1, 1];
    for (var i = 0; i < 2; i++) {
      var nc = s.her.c + dirs[i];
      if (nc < 0 || nc >= COLS) continue;
      if (blocked(s, s.her.r, s.her.c, 0, dirs[i])) continue;
      // Never step onto the opponent's square (that would be a
      // jump, not a shuffle).
      if (nc === s.player.c && s.her.r === s.player.r) continue;
      var d = dist[s.her.r * COLS + nc];
      if (d >= 0 && d <= TAUNT_MAX_HP) {
        return { type: 'move', r: s.her.r, c: nc };
      }
    }
    return null;
  }

  function aiEasy(s) {
    var hpBefore = shortestPath(s, 'her');
    var ppBefore = shortestPath(s, 'player');
    var best = null, bestGain = -Infinity;
    if (s.her.walls > 0) {
      var r, c;
      for (r = 1; r <= ROWS - 1; r++) {
        for (c = 0; c <= COLS - 2; c++) {
          if (!wallLegal(s, 'h', r, c)) continue;
          var t = applyClone(s, 'her', { type: 'wall', orient: 'h', r: r, c: c });
          var gain = shortestPath(t, 'player') - ppBefore;
          if (gain >= 2 && shortestPath(t, 'her') <= hpBefore
              && gain > bestGain) {
            bestGain = gain;
            best = { type: 'wall', orient: 'h', r: r, c: c };
          }
        }
      }
      for (r = 0; r <= ROWS - 2; r++) {
        for (c = 1; c <= COLS - 1; c++) {
          if (!wallLegal(s, 'v', r, c)) continue;
          var t2 = applyClone(s, 'her', { type: 'wall', orient: 'v', r: r, c: c });
          var gain2 = shortestPath(t2, 'player') - ppBefore;
          if (gain2 >= 2 && shortestPath(t2, 'her') <= hpBefore
              && gain2 > bestGain) {
            bestGain = gain2;
            best = { type: 'wall', orient: 'v', r: r, c: c };
          }
        }
      }
    }
    if (best) return best;
    var moves = pawnMoves(s, 'her');
    var bestMove = moves[0], bestDist = Infinity;
    for (var i = 0; i < moves.length; i++) {
      var t3 = applyClone(s, 'her', moves[i]);
      var d = shortestPath(t3, 'her');
      if (d < bestDist) { bestDist = d; bestMove = moves[i]; }
    }
    return bestMove;
  }

  // Medium: 1-ply — every legal action, best heuristic wins.
  function aiMedium(s) {
    var acts = legalActions(s, 'her');
    var best = acts[0], bestScore = -Infinity;
    for (var i = 0; i < acts.length; i++) {
      var sc = evaluate(applyClone(s, 'her', acts[i]));
      if (sc > bestScore) { bestScore = sc; best = acts[i]; }
    }
    return best;
  }

  // Hard: 2-ply alpha-beta-lite — score all her actions, take the
  // top 8, and for each take the player's best reply (the reply
  // that minimises her score). Pick the action whose worst reply
  // is best. An immediate win is returned at once. Top-8 (not all)
  // keeps the answer well under 2 s even on a phone: the full
  // reply search over every legal action is the slow part.
  function aiHard(s) {
    var acts = legalActions(s, 'her');
    var scored = acts.map(function (a, i) {
      return { a: a, i: i, sc: evaluate(applyClone(s, 'her', a)) };
    });
    scored.sort(function (x, y) {
      return y.sc !== x.sc ? y.sc - x.sc : x.i - y.i;
    });
    var top = scored.slice(0, 8);
    var best = top[0].a, bestValue = -Infinity;
    for (var i = 0; i < top.length; i++) {
      var s2 = applyClone(s, 'her', top[i].a);
      if (s2.her.r === ROWS - 1) return top[i].a;
      var pActs = legalActions(s2, 'player');
      var worst = Infinity;
      for (var j = 0; j < pActs.length; j++) {
        var v = evaluate(applyClone(s2, 'player', pActs[j]));
        if (v < worst) worst = v;
      }
      if (worst > bestValue) { bestValue = worst; best = top[i].a; }
    }
    return best;
  }

  function aiMove(s, level) {
    if (level === 'expert') return aiExpert(s);
    if (level === 'easy') return aiEasy(s);
    if (level === 'medium') return aiMedium(s);
    return aiHard(s);
  }

  var api = {
    COLS: COLS, ROWS: ROWS, WALLS: WALLS, WALL_RESERVE: WALL_RESERVE,
    createGame: createGame, clone: clone,
    blocked: blocked, shortestPath: shortestPath,
    wallLegal: wallLegal, pawnMoves: pawnMoves,
    legalActions: legalActions, applyAction: applyAction,
    applyClone: applyClone, evaluate: evaluate,
    mirrorState: mirrorState, mirrorAction: mirrorAction,
    aiMove: aiMove, aiEasy: aiEasy, aiMedium: aiMedium, aiHard: aiHard,
    // expert (single mode): pruned alpha-beta, iterative deepening
    evaluateExpert: evaluateExpert, candidateActions: candidateActions,
    goalDistMap: goalDistMap, aiExpert: aiExpert, expertStats: expertStats,
    // strategy layer: opening book + fast path (thin guide on
    // top of the search, not a replacement)
    OPENINGS: OPENINGS, OPENING_NAMES: OPENING_NAMES,
    pickOpening: pickOpening, bookMove: bookMove,
    fastRaceMove: fastRaceMove,
    // deliberate taunt (page-level feature, bounded and occasional)
    tauntMove: tauntMove, TAUNT_MAX_HP: TAUNT_MAX_HP,
    TAUNT_MIN_PP: TAUNT_MIN_PP, TAUNT_MAX_MOVES: TAUNT_MAX_MOVES
  };

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = api;
  } else {
    global.KishechkaBoard = api;
  }
})(typeof window !== 'undefined' ? window : globalThis);
