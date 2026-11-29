package tlc2.util;

import java.util.concurrent.Callable;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;

// Web Image cannot execute JDK FutureTask, even on the current thread.
public record CompletedTask<T>(T result, Throwable failure) implements Future<T> {
    public static <T> Future<T> run(Callable<T> task) {
        try {
            return new CompletedTask<>(task.call(), null);
        } catch (Throwable failure) {
            return new CompletedTask<>(null, failure);
        }
    }

    @Override public boolean cancel(boolean interrupt) { return false; }
    @Override public boolean isCancelled() { return false; }
    @Override public boolean isDone() { return true; }

    @Override
    public T get() throws ExecutionException {
        if (failure != null) throw new ExecutionException(failure);
        return result;
    }

    @Override
    public T get(long timeout, TimeUnit unit) throws ExecutionException {
        return get();
    }
}
