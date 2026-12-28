/* Minimal POSIX setrlimit + execvp wrapper for lock-free posix_spawn() under macOS Seatbelt.
 * Eliminates multithreaded Python fork() + preexec_fn page-table copy overhead while enforcing
 * identical RLIMIT_CPU, RLIMIT_FSIZE, and RLIMIT_NOFILE inside every isolated child sandbox.
 */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: plumb_rlimit_exec <cpu_sec> <fsize_bytes> <nofile> <cmd> [args...]\n");
        return 125;
    }
    struct rlimit rl;
    rlim_t cpu = (rlim_t)strtoull(argv[1], NULL, 10);
    rlim_t fsz = (rlim_t)strtoull(argv[2], NULL, 10);
    rlim_t nof = (rlim_t)strtoull(argv[3], NULL, 10);

    rl.rlim_cur = cpu;
    rl.rlim_max = cpu;
    if (setrlimit(RLIMIT_CPU, &rl) != 0) {
        perror("setrlimit(RLIMIT_CPU)");
        return 125;
    }

    rl.rlim_cur = fsz;
    rl.rlim_max = fsz;
    if (setrlimit(RLIMIT_FSIZE, &rl) != 0) {
        perror("setrlimit(RLIMIT_FSIZE)");
        return 125;
    }

    if (getrlimit(RLIMIT_NOFILE, &rl) != 0) {
        perror("getrlimit(RLIMIT_NOFILE)");
        return 125;
    }
    rlim_t target = (rl.rlim_max == RLIM_INFINITY || nof < rl.rlim_max) ? nof : rl.rlim_max;
    rl.rlim_cur = target;
    rl.rlim_max = target;
    if (setrlimit(RLIMIT_NOFILE, &rl) != 0) {
        perror("setrlimit(RLIMIT_NOFILE)");
        return 125;
    }

    execvp(argv[4], &argv[4]);
    perror("execvp");
    return (errno == ENOENT) ? 127 : 126;
}
